"""Run a candidate `accel_core` on the benchmark with Spire's Python simulator and the environment of env.py.

Same harness semantics as tb.sv (description.md): per cycle the harness drives the read responses and wr_ready, the
design answers; at the clock edge a write with wr_valid & wr_ready is committed, read requests enter the in-order
response queues, and the first cycle with done high ends the run. The output memory is then compared with Y = X·W.
Every test case runs under every environment seed; the cycle total is summed over all runs, as in tb.sv.

Defaults (shape, cases, seeds, credit limit) come from metadata.json next to this file, so a run here matches tb.sv.

With an `err` port (contract C3) a run ends at the first cycle with done or err high; in a fault-free run err is a
false alarm. Upsets (C3): for each fault-free run, `flips` further runs of the same case and environment seed, each
with one register bit inverted at a sampled cycle (registers and bit order as in the Lean bridge's `flipBit`). The
outcomes are counted as detected (err), masked (done, Y correct), corrupt (done, Y wrong) and hang (neither done nor
err by the bound, counted from reset release as in a fault-free run); a run with an upset must also keep the credit
limit until it ends. Corrupt, hang and a broken credit limit are errors. The bound is `--bound`, or else the design's
longest fault-free run seen here: over these runs and one seed of the adversary and of the slowest environment.

usage: pysim.py [design.py] [--env contention|det|adversary|slowest|phases] [--seeds K] [--cases C] [--bound B]
                [--quiet]
       design.py must define build() -> Netlist (default: context/starting_point.py)
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from env import (D_BOUND, DECIDED, ENVS, OFF_CAP, WINDOWED, Phases, Shape, XorShift32, adversary_ready,  # noqa: E402
                 garbage, make_cases, next_ready, read_latency, run_seed, w_word, x_word, y_elems)

from spire import Simulator  # noqa: E402


def load_build(path: Path):
    spec = importlib.util.spec_from_file_location("candidate", path)
    mod = importlib.util.module_from_spec(spec); sys.modules["candidate"] = mod; spec.loader.exec_module(mod)
    return mod.build


def run_case(sim: Simulator, sh: Shape, X, W, Y, *, env: str, seed: int, watchdog: int, credit: int = 0,
             has_err: bool = False, flip=None, bound: int = 0) -> dict:
    """One run. `flip` = (cycle, register, bit): invert that bit at the start of that cycle (an upset); the run must
    then end within `bound` cycles of reset release."""
    rnd = XorShift32(seed)
    na, nwd = sh.T * sh.D // sh.n, sh.D * sh.DP // sh.n
    qa, qw = [], []                      # (arrival cycle, address), in order; windowed: (cycle of the request, address)
    last = {"rda": 0, "rdw": 0}
    windowed = env in WINDOWED
    phases = Phases(seed) if env == "phases" else None
    fast = (0, 0, 0)
    gap_a = gap_w = gap_max = 0          # cycles in a row with a request outstanding and no response
    ready, off_run = 1, 0
    ga, gw = garbage(rnd, sh.n * sh.w), garbage(rnd, sh.n * sh.w)
    ymem = {}
    errors = []
    reads = writes = 0
    lat_max = off_max = out_max = credit_errors = 0
    sim.reset(True); sim.reset(False)
    t = 1                                # first operating cycle after reset release
    stopped = None
    while True:
        if flip is not None and t == flip[0]:
            sim.set(flip[1], sim.get(flip[1], signed=False) ^ (1 << flip[2]))
        if phases:
            fast = phases.tick()
        if windowed:                     # served in a fast phase, or when BoundedFair forces it
            va = bool(qa) and bool(fast[0] or gap_a >= OFF_CAP)
            vw = bool(qw) and bool(fast[1] or gap_w >= OFF_CAP)
            lat_max = max(lat_max, t - qa[0][0] if va else 0, t - qw[0][0] if vw else 0)
        else:                            # a latency per request: the response is due in cycle t
            va = bool(qa) and qa[0][0] == t
            vw = bool(qw) and qw[0][0] == t
        gap_a = gap_a + 1 if qa and not va else 0
        gap_w = gap_w + 1 if qw and not vw else 0
        gap_max = max(gap_max, gap_a, gap_w)
        sim.set("rda_valid", int(va)).set("rda_data", x_word(sh, X, qa[0][1]) if va else ga)
        sim.set("rdw_valid", int(vw)).set("rdw_data", w_word(sh, W, qw[0][1]) if vw else gw)
        if env in DECIDED:
            if fast[2]:
                ready, off_run = 1, 0
            else:                                 # look at the offered write first
                sim.set("wr_ready", 0).eval()
                ready, off_run = adversary_ready(off_run, sim.get("wr_valid", signed=False))
            off_max = max(off_max, off_run)
        sim.set("wr_ready", ready)
        sim.eval()
        if va: qa.pop(0)
        if vw: qw.pop(0)
        g = lambda name: sim.get(name, signed=False)
        if has_err and g("err"):
            stopped = "err"
            if flip is None:
                errors.append(f"err raised without a fault in cycle {t}")
            break
        if g("done"):                    # observation: the memory before this cycle's edge
            stopped = "done"
            break
        if flip is not None and t - 1 >= bound:
            stopped = "hang"
            break
        if g("wr_valid") and ready:
            ymem[g("wr_addr")] = g("wr_data"); writes += 1
        for ch, q, n_addr in (("rda", qa, na), ("rdw", qw, nwd)):
            if g(f"{ch}_req"):
                lat = read_latency(rnd, env)
                addr = g(f"{ch}_addr")
                if addr >= n_addr:
                    errors.append(f"{ch} address {addr} out of range in cycle {t}")
                arr = max(t + lat, last[ch] + 1)
                if not windowed:
                    lat_max = max(lat_max, arr - t)
                q.append((t if windowed else arr, addr)); last[ch] = arr; reads += 1
            out_max = max(out_max, len(q))
            if credit and len(q) > credit:       # outstanding at the end of the cycle (description: contract C1)
                credit_errors += 1
                errors.append(f"{len(q)} {'X' if ch == 'rda' else 'W'} requests outstanding in cycle {t}")
        ready, off_run = next_ready(ready, off_run, rnd(), env)
        off_max = max(off_max, off_run)
        ga, gw = garbage(rnd, sh.n * sh.w), garbage(rnd, sh.n * sh.w)
        sim.step(); t += 1
        if t > watchdog and flip is None:
            errors.append(f"watchdog: done not raised within {watchdog} cycles"); break
    if (not windowed and lat_max > D_BOUND) or gap_max > OFF_CAP or off_max > OFF_CAP:   # the harness, not the design
        errors.append(f"environment outside BoundedFair {D_BOUND}: latency {lat_max}, read gap {gap_max}, "
                      f"off-run {off_max}")
    cycles = t - 1
    m = (1 << sh.w_acc) - 1
    words_per_row = sh.DP // sh.n
    y_errors = []
    for a in range(sh.T * sh.DP // sh.n):
        if a not in ymem:
            y_errors.append(f"Y word {a} not written"); continue
        row, chunk = divmod(a, words_per_row)
        want = [Y[row * sh.DP + chunk * sh.n + k] & m for k in range(sh.n)]
        if y_elems(sh, ymem[a]) != want:
            y_errors.append(f"Y word {a}: got {y_elems(sh, ymem[a])} want {want}")
    if flip is None:
        errors += y_errors
    return {"cycles": cycles, "stopped": stopped, "y_ok": not y_errors, "reads": reads, "writes": writes,
            "errors": errors, "lat_max": lat_max, "gap_max": gap_max, "off_max": off_max, "out_max": out_max,
            "credit_errors": credit_errors}


def state_bits(net) -> list:
    """(register, bit) for every register bit, in the order of the Lean bridge's `flipBit`."""
    from spire.design_db.lean.bridge import registers
    return [(r, b) for r in registers(net) for b in range(r.typ.width)]


def run_all(net, sh: Shape, *, ncases: int, nseeds: int, seed: int, env: str = "contention", watchdog: int = 200000,
            credit: int = 0, flips: int = 0, bound: int = 0, floor: int = 0, on_case=None) -> dict:
    """Every case under every environment seed; totals as tb.sv prints them. With `flips`, then that many upset runs
    per fault-free run (contract C3), each to end by cycle `bound` (0: by the longest fault-free run, at least
    `floor`) and to keep the credit limit."""
    sim = Simulator(net)
    has_err = any(p.kind == "output" and p.name == "err" for p in net._ports)
    bits = state_bits(net) if flips else []
    tot = {"cycles": 0, "reads": 0, "writes": 0, "errors": 0, "runs": 0, "cycles_max": 0, "lat_max": 0, "gap_max": 0,
           "off_max": 0, "out_max": 0, "credit_errors": 0, "runs_violating": 0,
           "flips": 0, "masked": 0, "corrupt": 0, "detected": 0, "hangs": 0, "overdrawn": 0, "bound": 0}
    cases, lengths = list(make_cases(sh, ncases)), {}
    for k in range(nseeds):
        for c, (X, W, Y) in enumerate(cases):
            r = run_case(sim, sh, X, W, Y, env=env, seed=run_seed(seed, c, k), watchdog=watchdog, credit=credit,
                         has_err=has_err)
            for key in ("cycles", "reads", "writes", "credit_errors"):
                tot[key] += r[key]
            tot["runs_violating"] += r["credit_errors"] > 0
            for key in ("lat_max", "gap_max", "off_max", "out_max"):
                tot[key] = max(tot[key], r[key])
            tot["cycles_max"] = max(tot["cycles_max"], r["cycles"])
            tot["errors"] += len(r["errors"]); tot["runs"] += 1
            lengths[k, c] = r["cycles"]
            if on_case:
                on_case(k, c, r)
    if not flips:
        return tot
    tot["bound"] = bound or max(floor, tot["cycles_max"])
    for (k, c), cycles in lengths.items():
        X, W, Y = cases[c]
        pick = XorShift32(run_seed(seed, c, k) ^ 0xA5A5A5A5)           # where the upsets of this run strike
        for _ in range(flips):
            at, (reg, bit) = 1 + pick() % (cycles + 1), bits[pick() % len(bits)]
            f = run_case(sim, sh, X, W, Y, env=env, seed=run_seed(seed, c, k), watchdog=watchdog, credit=credit,
                         has_err=has_err, flip=(at, reg, bit), bound=tot["bound"])
            kind = {"err": "detected", "hang": "hangs"}.get(f["stopped"], "masked" if f["y_ok"] else "corrupt")
            tot[kind] += 1; tot["flips"] += 1; tot["overdrawn"] += f["credit_errors"] > 0
            what = [w for w, bad in ((f"hang: no done or err by cycle {tot['bound']}", kind == "hangs"),
                                     ("corrupt: done with a wrong Y", kind == "corrupt"),
                                     ("more requests outstanding than the credit limit", f["credit_errors"] > 0))
                    if bad]
            if what and on_case:
                on_case(k, c, {**f, "errors": [f"{'; '.join(what)} after flipping {reg.name}[{bit}] in cycle {at}"]})
    tot["errors"] += tot["hangs"] + tot["corrupt"] + tot["overdrawn"]
    return tot


def defaults() -> dict:
    meta = json.loads((HERE / "metadata.json").read_text()) if (HERE / "metadata.json").exists() else {}
    d = {"T": 8, "D": 8, "DP": 8, "n": 4, "w": 4, "cases": 6, "seeds": 16, "seed": 1}
    d.update(meta.get("params", {})); d.update(meta.get("harness", {}))
    d["credit"] = (meta.get("contract") or {}).get("credit_limit", 0)
    d["worst"] = (meta.get("contract") or {}).get("name") in ("C2", "C3")   # TB_CYCLES is the maximum over the runs
    d["flips"] = (meta.get("contract") or {}).get("flips_per_run", 0)
    return d


def main() -> int:
    d = defaults()
    ap = argparse.ArgumentParser()
    ap.add_argument("design", nargs="?", default=str(HERE / "context" / "starting_point.py"))
    ap.add_argument("--env", choices=ENVS, default="contention")
    ap.add_argument("--cases", type=int, default=d["cases"])
    ap.add_argument("--seeds", type=int, default=d["seeds"])
    ap.add_argument("--watchdog", type=int, default=200000)
    ap.add_argument("--flips", type=int, default=d["flips"], help="upset runs per fault-free run (C3)")
    ap.add_argument("--bound", type=int, default=0, help="upset runs must end by this cycle (default: see above)")
    ap.add_argument("--quiet", action="store_true")
    a = ap.parse_args()
    sh = Shape(d["T"], d["D"], d["DP"], d["n"], d["w"])
    net = load_build(Path(a.design))()

    def report(k, c, r):
        if not a.quiet or r["errors"]:
            print(f"seed {k} case {c}: cycles={r['cycles']} reads={r['reads']} writes={r['writes']} "
                  f"errors={len(r['errors'])}")
            for e in r["errors"][:5]:
                print("   ", e)

    floor = slow_errors = 0
    if a.flips and not a.bound:          # no bound given: also the design's runs in the two slow environments
        for e in ("adversary", "slowest"):
            r = run_all(net, sh, ncases=a.cases, nseeds=1, seed=d["seed"], env=e, watchdog=a.watchdog,
                        credit=d["credit"], on_case=report)
            floor, slow_errors = max(floor, r["cycles_max"]), slow_errors + r["errors"]
    tot = run_all(net, sh, ncases=a.cases, nseeds=a.seeds, seed=d["seed"], env=a.env, watchdog=a.watchdog,
                  credit=d["credit"], flips=a.flips, bound=a.bound, floor=floor, on_case=report)
    tot["errors"] += slow_errors
    cycles = tot["cycles_max"] if d["worst"] else tot["cycles"]
    print(f"TB_CYCLES total={cycles}\nTB_READS total={tot['reads']}\nTB_WRITES total={tot['writes']}")
    print(f"TB_RUNSTATS runs={tot['runs']} mean={tot['cycles'] / tot['runs']:.2f} max={tot['cycles_max']} "
          f"lat_max={tot['lat_max']} off_max={tot['off_max']} out_max={tot['out_max']} "
          f"credit_errors={tot['credit_errors']} gap_max={tot['gap_max']}")
    if a.flips:
        print(f"TB_FAULTS flips={tot['flips']} masked={tot['masked']} corrupt={tot['corrupt']} "
              f"detected={tot['detected']} hangs={tot['hangs']} overdrawn={tot['overdrawn']} bound={tot['bound']}")
    print("PASS" if tot["errors"] == 0 else f"FAIL errors={tot['errors']}")
    return 0 if tot["errors"] == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
