"""Replay the reported C1 timing and C2 upset witnesses on archived Verilog."""
import argparse
import csv
import runpy
import shutil
import subprocess
import tempfile
from pathlib import Path

from ..archive import RESULTS, read
from ..table import longest_run, violates

HERE = Path(__file__).resolve().parent
DATA = HERE / "witnesses"
C1_WINNER = "c6c5a82dad"
C2_DESIGN = "858902c2ac"


def build(work, contract, design_id, length):
    run = RESULTS / contract / "simulation"
    design = run / "designs" / design_id
    shutil.copyfile(design / "design.v", work / "design.v")
    template = (HERE / "tb_upset.sv.in").read_text()
    bits = []
    if contract == "c1":
        vectors, cases = run / "slot/vectors.dat", 6
        template = template.replace(".done(done), .err(err));", ".done(done));\n  assign err = 1'b0;")
    else:
        from spire.design_db.lean.bridge import registers

        vectors, cases = DATA / "c2.dat", 16
        net = runpy.run_path(str(design / "design.py"))["build"]()
        for reg in registers(net):
            for bit in range(reg.typ.width):
                bits.append(reg.name if reg.typ.width == 1 else f"{reg.name}[{bit}]")
    flips = "\n".join(f"      {i}: dut.{name} = ~dut.{name};" for i, name in enumerate(bits))
    template = template.replace("@NBITS@", str(len(bits))).replace("@FLIP_CASES@", flips)
    (work / "tb_flip.sv").write_text(template)
    shutil.copyfile(vectors, work / "vectors.dat")
    subprocess.run(["bash", HERE / "build.sh", work, f"-GNCASES={cases}", f"-GVL={length}",
                    "-GCREDIT=2", "-GNVMAX=24"], cwd=work, check=True)
    return bits


def simulate(work, *args):
    log = subprocess.check_output(["./obj_dir/simv", *args], cwd=work, text=True)
    if "TB_ERROR" in log or "TB_ENV_ERROR" in log or "TB_END" not in log:
        raise RuntimeError(log)
    return log


def traffic_cases(include_all):
    with (DATA / "c1.csv").open() as f:
        cases = [row for row in csv.DictReader(f) if include_all or row["design"] == C1_WINNER]
    evidence = read(RESULTS / "c1/simulation/adversarial.json")
    expected = {C1_WINNER}
    if include_all:
        expected = {key for key, record in evidence.items() if violates(record, router=False)}
    ids = [case["design"] for case in cases]
    if C1_WINNER not in expected or sorted(ids) != sorted(expected):
        raise ValueError(f"Expected one C1 witness per design {sorted(expected)}, found {ids}")
    for case in cases:
        record = evidence[case["design"]]
        if int(case["bound"]) != record["recorded"] or int(case["observed"]) != longest_run(record, router=False):
            raise ValueError(f"C1 witness differs from archived timing: {case}")
    return cases


def traffic(case):
    design = case["design"]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        build(work, "c1", design, case["length"])
        log = simulate(work, "+ENV=5", f"+VEC={DATA / design}.hex", "+V0=0", "+V1=1",
                       "+C0=4", "+C1=5", "+MODE=0", f"+BOUND={case['bound']}")
        if f"cycles={case['observed']} stop=1" not in log or "TB_END errors=0" not in log:
            raise RuntimeError(log)
        recorded = read(RESULTS / "c1/simulation/designs" / design / "metrics.json")["worst_cycles"]["value"]
        if int(case["observed"]) <= recorded or int(case["bound"]) != recorded:
            raise ValueError(f"Invalid witness for {design}")
        print(f"C1 {design} took {case['observed']} cycles, recorded {recorded}", flush=True)


def upset_args(case):
    env, c, idx, v = (int(case[k]) for k in ("env", "case", "bit", "vector"))
    args = [f"+ENV={env}", "+K0=0", "+K1=1", f"+C0={c}", f"+C1={c + 1}", "+MODE=3",
            "+AT=660", f"+IDX={idx}", "+BOUND=659", "+SHOW=1"]
    if env == 5:
        vectors = case["campaign"].replace("flips_", "vec_")
        args.extend([f"+VEC={DATA / vectors}.hex", f"+V0={v}", f"+V1={v + 1}"])
    return tuple(args)


def upset_cases():
    with (DATA / "c2.csv").open() as f:
        cases = list(csv.DictReader(f))
    evidence = read(RESULTS / "c2/simulation/adversarial.json")[C2_DESIGN]
    if not cases or len(cases) != evidence["flips"]["violations"] or evidence["recorded"] != 659:
        raise ValueError("Witness set does not match the recorded C2 campaign")
    # Different source labels can still select the same simulator inputs.
    if len({upset_args(case) for case in cases}) != len(cases):
        raise ValueError("Duplicate C2 upset witness")
    return cases


def upsets(cases):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        bits = build(work, "c2", C2_DESIGN, 32)
        for case in cases:
            idx = int(case["bit"])
            if bits[idx] != case["register"]:
                raise ValueError(f"Unexpected bit mapping for {case}")
            log = simulate(work, *upset_args(case))
            if "TB_VIOLATION kind=detected late=1 over=0" not in log or f"idx={idx} cycles=660 bound=659" not in log:
                raise RuntimeError(f"{case}\n{log}")
        print(f"C2 {C2_DESIGN} detected the upset at cycle 660 in all {len(cases)} cases, recorded 659")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="also replay all intermediate design witnesses")
    args = parser.parse_args()
    c1 = traffic_cases(args.all)
    c2 = upset_cases() if args.all else []
    for case in c1:
        traffic(case)
    if args.all:
        upsets(c2)


if __name__ == "__main__":
    main()
