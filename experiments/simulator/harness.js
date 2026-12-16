// The array around the generated designs: the grid, the read ports and the register stage of the router benchmarks'
// testbench (noc_grid and core_stage of the router contract's tb.sv; the ports with jitter of the tb.sv of the
// router contract for such ports), and the measurements the page shows. This part is written by hand; the cores
// and the routers are generated from their netlists. No DOM in here.
//
// The result is judged as the contracts state it. The core's contract: the Y memory that the writes its stage accepted
// before the tile's first `done` cycle leave behind is X · W (a write offered in that cycle does not count, and
// nothing after it is observed). The router's contract: a Y port stores for a tile exactly the writes its router
// accepted, in that order. A wrong word on the way, which a later write replaces, is counted and is not an error.
//
// Streaming (option sched): every tile computes several frames on a fixed schedule. Tile i starts frame f in cycle
// off[i] + f * period, with a new X for the frame and the same W, and writes the frame's result into a slot of its
// own. Between its frames, and before its first, a core is held in reset and its stage sees nothing of it. A core
// that is held keeps its clock: a register with reset stays at its reset value, one without reset loads its next
// value, as the flop does, so a frame starts from whatever the last one left in those.
// A frame's X is in the tile's memory `lead` cycles before the frame starts (sched.lead; the page passes the router's
// service bound), as the streaming theorem asks: a router may hand a core a word that is a few cycles old.
// A tile that is not done when the X of its next frame arrives ends the run.
const ArraySim = (() => {
  'use strict';
  const P32 = 4294967296;
  const rnd32 = s => { s ^= s << 13; s >>>= 0; s ^= s >>> 17; s ^= s << 5; return s >>> 0; };
  const s4 = v => ((v & 8) ? (v & 15) - 16 : (v & 15));
  const R_IN = ['c_rda_req', 'c_rda_addr', 'c_rdw_req', 'c_rdw_addr', 'c_wr_valid', 'c_wr_addr', 'c_wr_data',
    'xq_i_valid', 'xq_i_hop', 'xq_i_addr', 'xr_i_valid', 'xr_i_hop', 'xr_i_data', 'wq_i_valid', 'wq_i_hop',
    'wq_i_addr', 'wr_i_valid', 'wr_i_hop', 'wr_i_data', 'yw_i_valid', 'yw_i_hop', 'yw_i_addr', 'yw_i_data'];
  const R_OUT = ['c_rda_valid', 'c_rda_data', 'c_rdw_valid', 'c_rdw_data', 'c_wr_ready', 'xq_o_valid', 'xq_o_hop',
    'xq_o_addr', 'xr_o_valid', 'xr_o_hop', 'xr_o_data', 'wq_o_valid', 'wq_o_hop', 'wq_o_addr', 'wr_o_valid',
    'wr_o_hop', 'wr_o_data', 'yw_o_valid', 'yw_o_hop', 'yw_o_addr', 'yw_o_data'];
  const C_IN = ['rda_valid', 'rda_data', 'rdw_valid', 'rdw_data', 'wr_ready'];
  const C_OUT = ['rda_req', 'rda_addr', 'rdw_req', 'rdw_addr', 'wr_valid', 'wr_addr', 'wr_data', 'done'];
  const order = (list, names, what) => names.map(n => {
    const k = list.findIndex(x => x[0] === n);
    if (k < 0) throw new Error(what + ' has no port ' + n);
    return k;
  });
  const NONE = { v: 0, h: 0, a: 0, d: 0 };
  const flits = n => Array.from({ length: n }, () => ({ v: 0, h: 0, a: 0, d: 0 }));

  // the start values of a design's registers: the reset value, and for a register without reset zero (start = 0)
  // or bits drawn from start
  function startState(M, start, salt) {
    let rs = (start ^ Math.imul(0x9E3779B9, salt + 1)) >>> 0;
    if (rs === 0) rs = 1;
    return M.regs.map(r => {
      if (!r[3]) return BigInt(r[2]);
      if (!start) return 0n;
      let v = 0n;
      for (let b = 0; b < r[1]; b += 32) { rs = rnd32(rs); v |= BigInt(rs) << BigInt(b); }
      return v & ((1n << BigInt(r[1])) - 1n);
    });
  }

  // While reset is held the testbench clocks three times: a register with reset stays at its reset value, one
  // without reset loads its next value, as the flop does. I: the design's inputs during reset.
  function resetEdges(M, state, I) {
    const O = new Array(M.outputs.length).fill(0n);
    for (let e = 0; e < 3; e++) {
      M.step(state, I, O);
      for (let k = 0; k < M.regs.length; k++) if (!M.regs[k][3]) state[k] = BigInt(M.regs[k][2]);
    }
  }

  // opt: core, router (generated designs), jitter (0 never, 1 always, 2 in half the cycles, 3 in phases),
  // seed (memory contents and the jitter), start (0: registers without reset start at zero; else a seed for them),
  // hash (true: S.hash holds a checksum of every cycle's signals, for the comparison with the Verilog simulation),
  // quiet (true: from a tile's first `done` cycle on its stage sees no read request and no write of the core, and
  // `done` stays high; the core itself runs on),
  // sched ({ off: 16 start cycles, period, frames (1 to SLOTS), lead (cycles a frame's X is in the memory before
  // the frame starts; 0 if left out) }: streaming, see above; quiet is then on)
  const SLOTS = 4;
  function create(opt) {
    const core = opt.core, router = opt.router, seed = (opt.seed >>> 0) || 1;
    const S = { t: 0, core, router, seed, jitter: opt.jitter | 0, start: (opt.start >>> 0) || 0, wantHash: !!opt.hash,
      ri: order(router.inputs, R_IN, 'the router'), ro: order(router.outputs, R_OUT, 'the router'),
      ci: order(core.inputs, C_IN, 'the core'), co: order(core.outputs, C_OUT, 'the core'),
      RS: [], CS: [], RI: new Array(router.inputs.length).fill(0n), RO: new Array(router.outputs.length).fill(0n),
      CI: new Array(core.inputs.length).fill(0n), CO: new Array(core.outputs.length).fill(0n),
      xq: flits(16), wq: flits(16), yw: flits(16), xr: flits(16), wr: flits(16), xh: flits(4), wh: flits(4),
      stall: new Array(8).fill(0), js: 0, jleft: new Array(8).fill(0), jon: new Array(8).fill(0), late: 0,
      st: Array.from({ length: 16 }, () => ({ qa: 0, aa: 0, qw: 0, aw: 0, va: 0, da: 0, vw: 0, dw: 0, full: 0,
        ya: 0, yd: 0 })),
      xmem: [], wmem: [], yexp: [], ymem: Array.from({ length: 16 }, () => new Array(16).fill(null)),
      rout: null, cout: null, hash: 0, bits: new Uint8Array(16), doneAt: new Array(16).fill(-1), allDone: -1,
      finished: false, stored: 0, lastStore: 0, quiet: !!opt.quiet, seen: new Uint8Array(16),
      // the result: words right at each tile's first done (-1 before it; of its last frame), the sum over all tiles
      // and frames once all are done, and the words of the stored memories that are right when the run ends
      rightAtDone: new Array(16).fill(-1), right: -1, verified: -1,
      // the schedule: stream, frames F, period P, start cycles off, lead; per tile: run (the core is out of reset),
      // fr (its frame, -1 before the first), nxt (the cycle its next frame starts in), xold (the X of its last frame
      // while that of its next is in the memory already and the frame has not started); per tile and frame: startF,
      // doneF (the cycle of the first done, -1 before it), rightF; missed: a tile that was not done when the X of
      // its next frame arrived (input: true) or when that frame was to start
      stream: !!opt.sched, F: 1, P: 0, lead: 0, xold: new Array(16).fill(null),
      off: new Array(16).fill(0), run: new Uint8Array(16).fill(1),
      fr: new Array(16).fill(0), nxt: new Array(16).fill(-1), startF: [], doneF: [], rightF: [], missed: null,
      xf: [], yexpF: [], yslot: [],
      mon: { errors: [], nerr: 0, window: 0, readGap: 0, readyGap: 0, outMax: 0, reads: 0, answered: 0, writes: 0,
        qa: [], qw: [], ga: new Array(16).fill(0), gw: new Array(16).fill(0), gr: new Array(16).fill(0),
        // per tile: the writes its stage accepted and the Y port has not stored yet, and the memory that the writes
        // accepted before its first done leave behind; wrongStored: stored words that are not the result's; after:
        // read requests and accepted writes from a tile's first done cycle on
        acc: Array.from({ length: 16 }, () => []), shadow: Array.from({ length: 16 }, () => new Array(16).fill(null)),
        wrongStored: 0, after: 0,
        tile: Array.from({ length: 16 }, () => ({ window: 0, reads: 0, writes: 0, stored: 0, after: 0 })) } };
    for (let i = 0; i < 16; i++) {
      S.RS.push(startState(router, S.start, i)); S.CS.push(startState(core, S.start, 100 + i));
      resetEdges(router, S.RS[i], S.RI);             // every link and stage register is zero during reset
      S.CI[S.ci[4]] = 1n;                            // wr_ready: the stage's buffer is empty
      resetEdges(core, S.CS[i], S.CI);
      S.mon.qa.push([]); S.mon.qw.push([]);
    }
    let ms = (seed ^ 0x5851F42D) >>> 0;
    if (ms === 0) ms = 1;
    const product = (xm, wm) => {                    // Y word a: row a>>1, elements 4(a&1)..+3, sums of 11 bits
      const ye = [];
      for (let a = 0; a < 16; a++) {
        let v = 0;
        for (let e = 3; e >= 0; e--) {
          const j = (a & 1) * 4 + e;
          let acc = 0;
          for (let l = 0; l < 8; l++)
            acc += s4(xm[(a >> 1) * 2 + (l >> 2)] >> (4 * (l & 3))) * s4(wm[l * 2 + (j >> 2)] >> (4 * (j & 3)));
          v = v * 2048 + (acc & 2047);
        }
        ye.push(v);
      }
      return ye;
    };
    if (S.stream) {
      S.quiet = true; S.F = Math.max(1, Math.min(SLOTS, opt.sched.frames | 0)); S.P = opt.sched.period | 0;
      for (let i = 0; i < 16; i++) S.off[i] = Math.max(0, opt.sched.off[i] | 0);
      S.lead = Math.max(0, Math.min(opt.sched.lead | 0, S.P - 1));
    }
    S.xf.push([]); S.yexpF.push([]);
    for (let i = 0; i < 16; i++) {                  // a task per tile: 16 words of X and of W, four 4-bit elements each
      const xm = [], wm = [];
      for (let a = 0; a < 16; a++) {
        ms = rnd32(ms); xm.push((ms >>> 8) & 0xFFFF); ms = rnd32(ms); wm.push((ms >>> 8) & 0xFFFF);
      }
      S.xf[0].push(xm); S.wmem.push(wm); S.yexpF[0].push(product(xm, wm));
    }
    for (let f = 1; f < S.F; f++) {                  // the later frames: a new X per tile, the same W
      S.xf.push([]); S.yexpF.push([]);
      for (let i = 0; i < 16; i++) {
        const xm = [];
        for (let a = 0; a < 16; a++) { ms = rnd32(ms); xm.push((ms >>> 8) & 0xFFFF); }
        S.xf[f].push(xm); S.yexpF[f].push(product(xm, S.wmem[i]));
      }
    }
    for (let i = 0; i < 16; i++) {
      S.yslot.push(Array.from({ length: S.F }, () => new Array(16).fill(null)));
      S.startF.push(new Array(S.F).fill(-1)); S.doneF.push(new Array(S.F).fill(-1));
      S.rightF.push(new Array(S.F).fill(-1));
      const now = !S.stream || S.off[i] === 0;       // the tile runs from the first cycle on
      S.run[i] = now ? 1 : 0; S.fr[i] = now ? 0 : -1; S.nxt[i] = !S.stream ? -1 : now ? S.P : S.off[i];
      if (now) S.startF[i][0] = 0;
      S.xmem.push(S.xf[0][i]); S.yexp.push(S.yexpF[0][i]); S.ymem[i] = S.yslot[i][0];
    }
    S.js = (seed ^ 0x2545F491) >>> 0;
    if (S.js === 0) S.js = 1;
    return S;
  }

  function fail(S, msg, i) {
    S.mon.nerr++;
    if (S.mon.errors.length < 20) S.mon.errors.push({ t: S.t, tile: i, msg });
  }

  // what a core sees at its own ports in this cycle: the service it gets and the credit it keeps
  function monitor(S, co, st) {
    const M = S.mon;
    for (let i = 0; i < 16; i++) {
      const s = st[i], o = co[i], T = M.tile[i], late = S.seen[i] || o.done;   // late: from the frame's first done on
      // old: the memory the tile had until a few cycles ago, if it changed and the tile's frame has not started; an
      // answer to a read of the last frame, which the held core drops, may still carry a word of it
      const rd = (q, gap, valid, data, mem, req, addr, name, old) => {
        if (valid) {
          M.answered++;
          if (!q.length) fail(S, name + ' word without an outstanding request', i);
          else {
            const a = q.shift();
            if (data !== mem[i][a] && !(old && old[i] && data === old[i][a])) fail(S, 'wrong ' + name + ' word', i);
          }
          gap[i] = 0;
        } else gap[i] = q.length ? gap[i] + 1 : 0;
        if (req) { q.push(addr); M.reads++; T.reads++; if (late) { M.after++; T.after++; } }
        if (q.length > M.outMax) M.outMax = q.length;
        if (gap[i] + 1 > T.window) T.window = gap[i] + 1;
        if (gap[i] > M.readGap) M.readGap = gap[i];
      };
      rd(M.qa[i], M.ga, s.va, s.da, S.xmem, o.rda_req, o.rda_addr, 'X', S.xold);
      rd(M.qw[i], M.gw, s.vw, s.dw, S.wmem, o.rdw_req, o.rdw_addr, 'W', null);
      M.gr[i] = s.full ? M.gr[i] + 1 : 0;
      if (M.gr[i] + 1 > T.window) T.window = M.gr[i] + 1;
      if (M.gr[i] > M.readyGap) M.readyGap = M.gr[i];
      if (o.wr_valid && !s.full) {                   // the stage accepts a write
        M.writes++; T.writes++; M.acc[i].push(o.wr_addr, o.wr_data, S.fr[i]);
        if (late) { M.after++; T.after++; } else M.shadow[i][o.wr_addr] = o.wr_data;
      }
      if (T.window > M.window) M.window = T.window;
      S.bits[i] = o.rda_req | s.va << 1 | o.rdw_req << 2 | s.vw << 3 | o.wr_valid << 4 | (s.full ? 0 : 32) | o.done << 6;
    }
  }

  const fnv = (h, w) => Math.imul(h ^ w, 16777619) >>> 0;

  // ---- one clock cycle ----
  function step(S) {
    const RI = S.RI, RO = S.RO, CI = S.CI, CO = S.CO, ri = S.ri, ro = S.ro, ci = S.ci, cx = S.co, st = S.st;
    const rout = [], cout = [];
    let h = 0x811C9DC5;
    for (let i = 0; i < 16; i++) {
      const col = i & 3, row = i >> 2, s = st[i];
      const xqi = col < 3 ? S.xq[i + 1] : NONE, wqi = row < 3 ? S.wq[i + 4] : NONE, ywi = col > 0 ? S.yw[i - 1] : NONE;
      const xri = S.xr[i], wri = S.wr[i];
      RI[ri[0]] = BigInt(s.qa); RI[ri[1]] = BigInt(s.aa); RI[ri[2]] = BigInt(s.qw); RI[ri[3]] = BigInt(s.aw);
      RI[ri[4]] = BigInt(s.full); RI[ri[5]] = BigInt(s.ya); RI[ri[6]] = BigInt(s.yd);
      RI[ri[7]] = BigInt(xqi.v); RI[ri[8]] = BigInt(xqi.h); RI[ri[9]] = BigInt(xqi.a);
      RI[ri[10]] = BigInt(xri.v); RI[ri[11]] = BigInt(xri.h); RI[ri[12]] = BigInt(xri.d);
      RI[ri[13]] = BigInt(wqi.v); RI[ri[14]] = BigInt(wqi.h); RI[ri[15]] = BigInt(wqi.a);
      RI[ri[16]] = BigInt(wri.v); RI[ri[17]] = BigInt(wri.h); RI[ri[18]] = BigInt(wri.d);
      RI[ri[19]] = BigInt(ywi.v); RI[ri[20]] = BigInt(ywi.h); RI[ri[21]] = BigInt(ywi.a); RI[ri[22]] = BigInt(ywi.d);
      S.router.step(S.RS[i], RI, RO);
      const n = k => Number(RO[ro[k]]);
      const r = { va: n(0), da: n(1), vw: n(2), dw: n(3), ready: n(4),
        xq: { v: n(5), h: n(6), a: n(7), d: 0 }, xr: { v: n(8), h: n(9), a: 0, d: n(10) },
        wq: { v: n(11), h: n(12), a: n(13), d: 0 }, wr: { v: n(14), h: n(15), a: 0, d: n(16) },
        yw: { v: n(17), h: n(18), a: n(19), d: n(20) } };
      rout.push(r);
      CI[ci[0]] = BigInt(s.va); CI[ci[1]] = BigInt(s.da); CI[ci[2]] = BigInt(s.vw); CI[ci[3]] = BigInt(s.dw);
      CI[ci[4]] = s.full ? 0n : 1n;
      S.core.step(S.CS[i], CI, CO);
      const m = k => Number(CO[cx[k]]);
      const c = { rda_req: m(0), rda_addr: m(1), rdw_req: m(2), rdw_addr: m(3), wr_valid: m(4), wr_addr: m(5),
        wr_data: m(6), done: m(7) };
      if (S.quiet) {                                 // what the stage sees: nothing unless the core runs its frame
        const dn = S.seen[i] || (S.run[i] && c.done);
        if (dn || !S.run[i]) { c.rda_req = 0; c.rdw_req = 0; c.wr_valid = 0; }
        c.done = dn ? 1 : 0;
      }
      cout.push(c);
      if (S.wantHash) {
        h = fnv(h, r.xq.v | r.xq.h << 1 | r.xq.a << 3 | r.wq.v << 7 | r.wq.h << 8 | r.wq.a << 10 | r.yw.v << 14 |
          r.yw.h << 15 | r.yw.a << 17 | r.xr.v << 21 | r.xr.h << 22 | r.wr.v << 24 | r.wr.h << 25);
        h = fnv(h, (r.xr.d | r.wr.d << 16) >>> 0);
        h = fnv(h, r.yw.d % P32);
        h = fnv(h, Math.floor(r.yw.d / P32) | r.va << 12 | r.vw << 13 | r.ready << 14);
        h = fnv(h, (r.da | r.dw << 16) >>> 0);
        h = fnv(h, c.rda_req | c.rda_addr << 1 | c.rdw_req << 5 | c.rdw_addr << 6 | c.wr_valid << 10 |
          c.wr_addr << 11 | c.done << 15 | Math.floor(c.wr_data / P32) << 16);
        h = fnv(h, c.wr_data % P32);
      }
    }
    S.hash = h;
    for (let r = 0; r < 4; r++) {                    // the Y ports store what stands at the east end of each row
      const f = S.yw[4 * r + 3];
      if (!f.v) continue;
      const i = 4 * r + 3 - f.h;
      S.stored++; S.lastStore = S.t; S.mon.tile[i].stored++;
      const q = S.mon.acc[i];
      if (!q.length) fail(S, 'a Y word is stored that the core did not write', i);
      else if (q[0] !== f.a || q[1] !== f.d) fail(S, 'the stored Y word ' + f.a + ' is not the core\'s next write', i);
      else if (q[2] !== S.fr[i]) fail(S, 'a Y word of frame ' + (q[2] + 1) + ' arrives after the next one started', i);
      q.splice(0, 3);
      if (f.d !== S.yexp[i][f.a]) S.mon.wrongStored++;
      S.ymem[i][f.a] = f.d;
    }
    monitor(S, cout, st);
    for (let i = 0; i < 16; i++) if (cout[i].done && !S.seen[i]) {   // a frame's first done cycle: its result is judged
      const fr = S.fr[i];
      let n = 0;
      for (let a = 0; a < 16; a++) if (S.mon.shadow[i][a] === S.yexp[i][a]) n++;
      S.doneF[i][fr] = S.t; S.rightF[i][fr] = n;
      if (fr === S.F - 1) { S.doneAt[i] = S.t; S.rightAtDone[i] = n; }
      if (n < 16) fail(S, 'at done ' + n + ' of 16 result words are right', i);
    }
    if (S.allDone < 0 && S.doneAt.every(d => d >= 0)) {
      S.allDone = S.t; S.right = 0;
      for (let i = 0; i < 16; i++) for (let f = 0; f < S.F; f++) S.right += S.rightF[i][f];
    }

    // ---- the clock edge: the read ports (with their hold register), the links, the stages, the next stalls ----
    const nxr = [], nwr = [], nxh = flits(4), nwh = flits(4);
    for (let i = 0; i < 16; i++) {
      if (i % 4 === 0) {
        const p = i >> 2, f = S.xq[i], d = S.xmem[i + f.h][f.a], hold = S.xh[p];
        if (hold.v) nxr.push({ v: 1, h: hold.h, a: 0, d: hold.d });
        else if (S.stall[p]) nxr.push({ v: 0, h: 0, a: 0, d: 0 });
        else nxr.push({ v: f.v, h: f.h, a: 0, d });
        if (hold.v || S.stall[p]) { nxh[p] = { v: f.v, h: f.h, a: 0, d }; if (f.v) S.late++; }
      } else nxr.push(rout[i - 1].xr);
      if (i < 4) {
        const f = S.wq[i], d = S.wmem[i + 4 * f.h][f.a], hold = S.wh[i];
        if (hold.v) nwr.push({ v: 1, h: hold.h, a: 0, d: hold.d });
        else if (S.stall[4 + i]) nwr.push({ v: 0, h: 0, a: 0, d: 0 });
        else nwr.push({ v: f.v, h: f.h, a: 0, d });
        if (hold.v || S.stall[4 + i]) { nwh[i] = { v: f.v, h: f.h, a: 0, d }; if (f.v) S.late++; }
      } else nwr.push(rout[i - 4].wr);
    }
    for (let i = 0; i < 16; i++) {
      const s = st[i], r = rout[i], c = cout[i];
      s.qa = c.rda_req; s.aa = c.rda_addr; s.qw = c.rdw_req; s.aw = c.rdw_addr;
      s.va = r.va; s.da = r.da; s.vw = r.vw; s.dw = r.dw;
      if (s.full) { if (r.ready) s.full = 0; }
      else if (c.wr_valid) { s.full = 1; s.ya = c.wr_addr; s.yd = c.wr_data; }
      S.xq[i] = r.xq; S.wq[i] = r.wq; S.yw[i] = r.yw;
      // the tile's sequencer: done is latched, and with a schedule the core is held in reset from the next cycle on
      const was = S.seen[i], held = S.stream && !S.run[i];
      if (c.done && !was) { S.seen[i] = 1; if (S.stream) S.run[i] = 0; }
      // the X of the tile's next frame is in its memory from the next cycle on, lead cycles before that frame
      // starts; a tile that is not done by the end of this cycle would read the inputs of two frames
      if (S.stream && S.fr[i] >= 0 && S.fr[i] + 1 < S.F && S.t + 1 === S.nxt[i] - S.lead) {
        if (S.lead > 0 && !S.seen[i]) {
          fail(S, 'not done when the X of its frame ' + (S.fr[i] + 2) + ' arrives', i);
          if (!S.missed) S.missed = { tile: i, frame: S.fr[i] + 1, at: S.nxt[i] - S.lead, input: true };
        }
        S.xold[i] = S.xmem[i]; S.xmem[i] = S.xf[S.fr[i] + 1][i];
      }
      if (S.stream && S.t + 1 === S.nxt[i] && S.fr[i] + 1 < S.F) {   // its next frame starts with the next cycle
        const M = S.mon, fr = S.fr[i] + 1;
        if (S.fr[i] >= 0 && !was) {
          fail(S, 'not done when its frame ' + (fr + 1) + ' is to start', i);
          if (!S.missed) S.missed = { tile: i, frame: fr, at: S.nxt[i] };
        } else if (M.acc[i].length || M.qa[i].length || M.qw[i].length || s.full)
          fail(S, 'frame ' + (fr + 1) + ' starts before the last one has drained', i);
        S.run[i] = 1; S.seen[i] = 0; S.fr[i] = fr; S.nxt[i] += S.P; S.startF[i][fr] = S.t + 1;
        S.xold[i] = null; S.yexp[i] = S.yexpF[fr][i]; S.ymem[i] = S.yslot[i][fr];
        M.shadow[i] = new Array(16).fill(null); M.tile[i].stored = 0;
      }
      if (held || (S.stream && !S.run[i])) {         // reset was high at this clock edge or rises after it
        const R = S.core.regs, cs = S.CS[i];
        for (let k = 0; k < R.length; k++) if (!R[k][3]) cs[k] = BigInt(R[k][2]);
      }
    }
    S.xr = nxr; S.wr = nwr; S.xh = nxh; S.wh = nwh;
    for (let p = 0; p < 8; p++) {
      const u = S.js = rnd32(S.js), jm = S.jitter;
      if (jm === 3 && S.jleft[p] === 0) { S.jon[p] ^= 1; S.jleft[p] = 1 + (u >>> 8) % 12; }
      if (jm === 3) S.jleft[p]--;
      S.stall[p] = (jm === 1 || (jm === 2 && ((u >>> 8) & 1)) || (jm === 3 && S.jon[p])) ? 1 : 0;
    }
    S.rout = rout; S.cout = cout; S.t++;
    if (S.missed) S.finished = true;                 // the schedule is broken: the run ends here
    if (S.allDone >= 0 && !S.finished) {
      const idle = !S.yw.some(f => f.v) && !st.some(s => s.full);
      if ((idle && S.stored >= 256 * S.F) || S.t > S.allDone + 80) {   // every slot of every tile is read once more
        S.finished = true; S.verified = 0;
        for (let i = 0; i < 16; i++) for (let f = 0; f < S.F; f++) for (let a = 0; a < 16; a++)
          if (S.yslot[i][f][a] === S.yexpF[f][i][a]) S.verified++;
      }
    }
  }

  return { create, step, SLOTS };
})();
if (typeof module !== 'undefined') module.exports = ArraySim;
