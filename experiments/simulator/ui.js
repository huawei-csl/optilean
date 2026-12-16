// The page around ArraySim: the choices, the contract that follows from them, the drawing and the measurements.
(() => {
  'use strict';
  const $ = id => document.getElementById(id);
  const D = OPTILEAN;
  const VW = 960, VH = 804, RX0 = 190, RY0 = 170, PX = 190, PY = 170, HN = 96;
  const rx = i => RX0 + PX * (i & 3), ry = i => RY0 + PY * (i >> 2);
  const reduced = matchMedia('(prefers-reduced-motion: reduce)').matches;
  const cfg = { core: D.start.core, router: D.start.router, ports: 0, seed: 1, speed: 55, rstart: false, x: true,
    w: true, y: true, dim: false, tile: 5, quiet: false,
    // the schedule: once (all tiles together, one frame) or a stagger; period and step follow the bounds until typed
    // lead: how many cycles before a frame's start its X is in the memory; the service bound until typed
    sched: 'once', frames: 3, period: 0, stagger: 0, periodAuto: true, staggerAuto: true, offs: new Array(16).fill(0),
    lead: 0, leadAuto: true };
  const grid = $('grid'), wave = $('wave'), gctx = grid.getContext('2d'), wctx = wave.getContext('2d');
  let S, K, playing = false, frac = 1, last = 0, acc = 0, clock = 0, dirty = true, uiDirty = true, limit = 8000;
  let hist, hpos, col = {}, scale = 1, flying = [];
  const fx = { x: new Float64Array(256), w: new Float64Array(256), y: new Float64Array(256), xp: new Float64Array(4),
    wp: new Float64Array(4), yp: new Float64Array(4), sx: new Uint8Array(256), sw: new Uint8Array(256) };
  const Bs = 'B<sub>s</sub>', Bc = 'B<sub>c</sub>', Ba = '<span class="ov">B</span><sub>s</sub>';
  const num = (v, d) => v.toLocaleString('en-US', { minimumFractionDigits: d, maximumFractionDigits: d });

  // ---- the contract that follows from the choice ----
  function contract() {
    const c = D.cores.find(x => x.id === cfg.core), r = D.routers.find(x => x.id === cfg.router);
    const jit = cfg.ports !== 0, routerOK = !jit || r.ports === 'jitter';
    let claim = null;
    if (routerOK) for (const cl of c.claims)
      if (cl.assumed >= r.bound && (!claim || cl.bound < claim.bound)) claim = cl;
    const tight = c.claims.reduce((a, b) => (b.bound < a.bound ? b : a));
    const theorem = claim && !jit ? D.theorems.find(t => t.core === c.id && t.router === r.id) : null;
    // stream: the streaming theorem is checked for this pair with these ports, at the bound that applies
    const stream = !claim ? null : D.streams.find(t => t.core === c.id && t.router === r.id &&
      t.bound === claim.bound && (!jit || t.ports === 'jitter'));
    // proved: the bound that applies is one a Lean proof gives; a core admitted by simulation only has a recorded one
    return { c, r, jit, routerOK, bs: routerOK ? r.bound : null, claim, tight, theorem, stream,
      proved: !!claim && claim.kind === 'proved' };
  }
  // The schedule. A frame may start every `period` cycles. The shortest period the contracts allow is the core's
  // bound plus twice the service bound: after done the last word may wait that long for its router and travel that
  // long to its memory. Without a bound that applies, the core's tightest bound stands in and nothing is guaranteed.
  // A frame's X is in the memory `lead` cycles before the frame starts, as the streaming theorem asks: a router may
  // hand a core a word that is up to k cycles old. The lead can be set from the k proved for the chosen router up
  // to its service bound, which is the k its contract allows in general, and is the service bound until typed.
  const minPeriod = () => (K.claim ? K.claim.bound : K.tight.bound) + 2 * K.r.bound;
  const leadRange = () => [Math.min(K.r.k == null ? K.r.bound : K.r.k, K.r.bound), K.r.bound];
  const GROUP = { row: i => i >> 2, col: i => i & 3, diag: i => ((i >> 2) + (i & 3)) & 3 };
  const offsets = () => cfg.sched === 'custom' ? cfg.offs.slice()
    : Array.from({ length: 16 }, (_, i) => GROUP[cfg.sched](i) * cfg.stagger);
  const schedule = () => cfg.sched === 'once' ? null
    : { off: offsets(), period: cfg.period, frames: cfg.frames, lead: cfg.lead };
  function showSchedule() {
    const on = cfg.sched !== 'once', min = minPeriod();
    if (cfg.periodAuto || cfg.period < min) { cfg.period = Math.ceil(min / 4) * 4; cfg.periodAuto = true; }
    if (cfg.staggerAuto) cfg.stagger = Math.floor(cfg.period / 4);
    const [lo, hi] = leadRange();
    if (cfg.leadAuto || cfg.lead < lo || cfg.lead > hi) { cfg.lead = hi; cfg.leadAuto = true; }
    $('lead').min = lo; $('lead').max = hi; $('lead').value = cfg.lead;
    for (const id of ['f-frames', 'f-period', 'f-lead']) $(id).hidden = !on;
    $('f-stagger').hidden = !on || cfg.sched === 'custom';
    $('offs').hidden = cfg.sched !== 'custom';
    $('period').min = min; $('period').value = cfg.period; $('stagger').value = cfg.stagger;
    $('frames').value = cfg.frames;
    for (let i = 0; i < 16; i++) $('off' + i).value = cfg.offs[i];
    $('quiet').disabled = on;
    if (on) $('quiet').checked = true;
    const what = { row: 'the tiles of a row together, each row a step after the one above',
      col: 'the tiles of a column together, each column a step after the one to its left',
      diag: 'the tiles of a diagonal together, each diagonal a step after the last', custom: 'at the cycle you set' };
    $('sched-note').innerHTML = !on ? `Every core starts in cycle 0 and computes one frame. Streaming repeats this ` +
      `on a fixed schedule, with the tiles started at different times.`
      : `Every tile computes ${cfg.frames} frame${cfg.frames > 1 ? 's' : ''}, one per period: ${what[cfg.sched]}. A ` +
        `frame brings a new X, W stays, and the result goes to a memory slot of its own. Between frames a core is ` +
        `held in reset and is silent. A frame's X is in the memory <b>${cfg.lead}</b> cycles before the frame ` +
        `starts` + (lo < hi ? `: you can set it from <b>k = ${lo}</b>, proved for this router, to <b>${Bs} = ` +
          `${hi}</b>, which its contract allows for any router` : '') +
        `. The shortest period is <b>${Bc} + 2 · ${Bs} = ${min}</b> cycles` +
        (K.proved ? `, which the two proofs allow.` : (K.claim ? `. This bound is only seen in simulation`
          : `. No bound applies to this choice, and the core's tightest bound stands in`) + `, so the schedule is ` +
          `not guaranteed: a tile that is not done when the X of its next frame arrives ends the run.`);
  }

  function facts(d) {
    const p = ['design ' + d.id];
    if (d.area) p.push(num(d.area, 1) + ' µm²');
    if (d.delay) p.push(num(d.delay, 0) + ' ps');
    if (d.regbits) p.push(d.regbits + ' register bits');
    return p.join(' · ');
  }
  function showContract() {
    K = contract();
    const { c, r, jit, routerOK, claim } = K;
    $('core-claim').innerHTML = c.claims.map(cl => {
      const on = claim === cl || (!claim && c.claims.length === 1);
      const how = cl.kind === 'proved' ? 'Proved' : 'Not proved, seen in simulation';
      return `<span${on ? '' : ' style="opacity:.62"'}>${how}: done within <b>${Bc} = ${cl.bound}</b> cycles if ` +
        `every channel is served within <b>${cl.assumed}</b>.</span>`;
    }).join('<br>') + (c.track === 'sim' && c.adversarial > c.claims[0].bound
      ? `<br><span>An adversarial search found a run of <b>${c.adversarial}</b> cycles.</span>` : '');
    $('core-facts').textContent = facts(c);
    $('router-claim').innerHTML = `Proved: every channel of every core is served within <b>${Bs} = ${r.bound}</b> ` +
      `cycles, for ports that answer ${r.ports === 'jitter' ? 'after 1 or 2 cycles, whichever they choose'
        : 'after 1 cycle'}.` + (r.k == null ? '' : ` A word a core reads is at most <b>k = ${r.k}</b> cycles old.`) +
      (routerOK ? '' : ' <b>Not proved for the ports selected.</b>');
    $('router-facts').textContent = facts(r);
    const v = $('verdict');
    v.className = 'card verdict' + (K.proved ? '' : ' open');
    if (claim && !K.proved) {
      $('v-head').textContent = `No proof that the tiles are done within ${claim.bound} cycles`;
      $('v-claim').innerHTML = `A simulation gate admitted this core. Its ${claim.bound} cycles are the longest run ` +
        `of that gate's testbench, so they bound nothing.` + (c.adversarial > claim.bound
          ? ` A search for slow memory sides found ${c.adversarial}.` : '') + ` Run it and compare.`;
    } else if (claim) {
      $('v-head').textContent = `Every tile is done within ${claim.bound} cycles`;
      $('v-claim').innerHTML = `The router proves service within ${r.bound}. The core's proof assumes service ` +
        `within ${claim.assumed}. Since ${r.bound} ≤ ${claim.assumed}, the core's bound holds for all sixteen ` +
        `tiles.` + (!K.theorem ? '' : K.theorem.bound === claim.bound
          ? ' <b>Checked as one Lean theorem for this pair.</b>'
          : ` Checked as one Lean theorem for this pair at ${K.theorem.bound} cycles. The tighter bound is the ` +
            `core's second proof.`) + (cfg.sched === 'once' ? '' : ` With a schedule the same bound holds for ` +
          `every frame, for every start cycle per tile and every period of at least ${Bc} + 2 · ${Bs}, with a ` +
          `frame's X in the memory at least k cycles before the frame starts.` + (K.stream
            ? ' <b>Checked as one Lean theorem for this pair.</b>'
            : ` A Lean theorem states this for any core and router that keep their contracts, with either kind ` +
              `of read port. It is checked with the stored proofs for ` + D.streams.map(t => `core ${t.core} ` +
                `behind router ${t.router}` + (t.ports === 'jitter' ? ' (ports with jitter)' : '')).join('; ') +
              `, and rests on the two separate proofs for this pair.`));
    } else if (!routerOK) {
      $('v-head').textContent = 'No guarantee for this choice';
      $('v-claim').innerHTML = `This router's proof assumes ports that answer after exactly 1 cycle. With jitter ` +
        `nothing bounds the service the cores get, so the core's bound does not apply. Run it and see what happens.`;
    } else {
      $('v-head').textContent = 'No guarantee for this pair';
      $('v-claim').innerHTML = `The router proves service within ${r.bound}. This core's proof assumes service ` +
        `within ${K.tight.assumed}, which is less, so its bound of ${K.tight.bound} does not apply.`;
    }
    const bars = cfg.sched === 'once' ? `One bar per tile, by row and column: the cycles until its core is done.`
      : `One row per tile and one bar per frame, from the frame's start to its done; the number is the longest frame.`;
    const line = cfg.sched === 'once' ? 'The line is' : 'Each line is a frame\'s start plus';
    $('tiles-note').innerHTML = claim
      ? `${bars} ${line} the ${K.proved ? 'proved bound' : 'bound seen in simulation, which is not proved,'} ` +
        `${Bc} = ${claim.bound}.`
      : `${bars} No bound applies to this choice.`;
    showSchedule();
  }

  // ---- runs ----
  function reset() {
    showContract();
    S = ArraySim.create({ core: D.designs[cfg.core], router: D.designs[cfg.router], jitter: cfg.ports,
      seed: cfg.seed, start: cfg.rstart ? cfg.seed + 7919 : 0, quiet: cfg.quiet, sched: schedule() });
    limit = S.stream ? Math.max(...S.off) + S.F * S.P + 600 : 8000;
    const rows = $('tiles').children;                // a bar and a line per frame in every tile's track
    for (let i = 0; i < 16; i++) rows[i * 3 + (i >> 2) + 1].innerHTML = '<i></i>'.repeat(S.F) + '<u></u>'.repeat(S.F);
    $('st-done-k').textContent = S.stream ? 'Frames done' : 'Tiles done';
    $('m-done-k').textContent = S.stream ? 'Longest frame so far' : 'Slowest tile so far';
    frac = 1; acc = 0; clock = 0; hpos = 0; flying = [];
    hist = Array.from({ length: 16 }, () => new Uint8Array(HN));
    for (const k of ['x', 'w', 'y', 'xp', 'wp', 'yp']) fx[k].fill(-1e9);
    fx.sx.fill(0); fx.sw.fill(0);
    dirty = uiDirty = true;
  }
  function advance() {
    const now = clock;
    for (let k = 0; k < 4; k++) {                    // what the memory ports see in this cycle
      let f = S.xq[4 * k];
      if (f.v) { const t = 4 * k + f.h; fx.x[t * 16 + f.a] = now; fx.sx[t * 16 + f.a] = 1; fx.xp[k] = now; }
      f = S.wq[k];
      if (f.v) { const t = k + 4 * f.h; fx.w[t * 16 + f.a] = now; fx.sw[t * 16 + f.a] = 1; fx.wp[k] = now; }
      f = S.yw[4 * k + 3];
      if (f.v) { fx.y[(4 * k + 3 - f.h) * 16 + f.a] = now; fx.yp[k] = now; }
    }
    const was = S.stream ? S.fr.slice() : null;
    ArraySim.step(S);
    if (was) for (let i = 0; i < 16; i++) if (S.fr[i] !== was[i]) {   // a new frame: its memories are unread again
      fx.sx.fill(0, i * 16, i * 16 + 16); fx.sw.fill(0, i * 16, i * 16 + 16);
    }
    for (let i = 0; i < 16; i++) hist[i][hpos] = S.bits[i];
    hpos = (hpos + 1) % HN;
    uiDirty = true;
  }
  const over = () => S.finished || S.t >= limit;
  // a tile's frames: the longest one so far, counting a running frame up to now, and whether the tile rests
  function frames(i) {
    let longest = 0, worst = -1;
    for (let f = 0; f < S.F; f++) {
      const s = S.startF[i][f], d = S.doneF[i][f];
      if (s < 0) continue;
      longest = Math.max(longest, (d >= 0 ? d : S.t) - s);
      if (d >= 0) worst = Math.max(worst, d - s);
    }
    return { longest, worst, rests: S.fr[i] >= 0 && S.doneF[i][S.fr[i]] >= 0 };
  }
  function finish() { while (!over()) advance(); flying = flights(); playing = false; frac = 1; dirty = true; }

  // ---- where things are, in the drawing's coordinates ----
  const XQ = i => [rx(i) - ((i & 3) ? 95 : 59), ry(i) - 14], XR = i => [rx(i) - ((i & 3) ? 95 : 59), ry(i)];
  const YW = i => [rx(i) + ((i & 3) < 3 ? 95 : 54), ry(i) + 14];
  const WQ = i => [rx(i) - 9, ry(i) - ((i >> 2) ? 85 : 53)], WR = i => [rx(i) + 9, ry(i) - ((i >> 2) ? 85 : 53)];
  const RT = (i, dx, dy) => [rx(i) + (dx || 0), ry(i) + (dy || 0)], CO = (i, d) => [rx(i) + 82 + d, ry(i) + 78 - d];
  // the words in flight after the last clock edge: each goes from where it stood to where it stands now
  function flights() {
    const L = [], add = (ch, kind, owner, from, to) => L.push({ ch, kind, owner, from, to });
    for (let i = 0; i < 16; i++) {
      const col = i & 3, row = i >> 2, s = S.st[i];
      let f = S.xq[i];
      if (f.v) add('x', 'q', i + f.h, f.h ? XQ(i + 1) : RT(i, 0, -14), XQ(i));
      f = S.xr[i];
      if (f.v) add('x', 'r', i + f.h, col ? XR(i - 1) : [89, ry(i) - 7], XR(i));
      f = S.wq[i];
      if (f.v) add('w', 'q', i + 4 * f.h, f.h ? WQ(i + 4) : RT(i, -9, 0), WQ(i));
      f = S.wr[i];
      if (f.v) add('w', 'r', i + 4 * f.h, row ? WR(i - 4) : [rx(i), 81], WR(i));
      f = S.yw[i];
      if (f.v) add('y', 'w', i - f.h, f.h ? YW(i - 1) : RT(i, 0, 14), YW(i));
      if (s.qa) add('x', 'q', i, CO(i, -7), RT(i, 22, 22));
      if (s.qw) add('w', 'q', i, CO(i, 0), RT(i, 26, 26));
      if (s.va) add('x', 'r', i, RT(i, 22, 22), CO(i, -7));
      if (s.vw) add('w', 'r', i, RT(i, 26, 26), CO(i, 0));
      if (s.full) add('y', 'w', i, [rx(i) + 46, ry(i) + 38], [rx(i) + 46, ry(i) + 38]);
    }
    return L;
  }

  // ---- drawing ----
  const SANS = '"Inter", "Helvetica Neue", Arial, sans-serif', MONO = '"JetBrains Mono", ui-monospace, monospace';
  const DISP = '"Poppins", "Helvetica Neue", Arial, sans-serif';
  function readTheme() {
    const cs = getComputedStyle(document.documentElement);
    for (const k of 'bg surface surface-2 ink ink-2 ink-3 line line-2 x w y bad pale brand warn'.split(' '))
      col[k] = cs.getPropertyValue('--' + k).trim();
    dirty = true;
  }
  const glow = (ts, t0) => Math.max(0, 1 - (ts - t0) / 600);
  function box(c, x, y, w, h, fill, stroke, lw) {
    if (fill) { c.fillStyle = fill; c.fillRect(x, y, w, h); }
    if (stroke) { c.strokeStyle = stroke; c.lineWidth = lw || 1.2; c.strokeRect(x, y, w, h); }
  }
  function text(c, s, x, y, font, fill, align) {
    c.font = font; c.fillStyle = fill; c.textAlign = align || 'left'; c.textBaseline = 'middle'; c.fillText(s, x, y);
  }
  function cells(c, ts, ch, x0, y0, tile, horiz) {   // the 16 words of one tile in a memory
    for (let a = 0; a < 16; a++) {
      const g = glow(ts, fx[ch][tile * 16 + a]);
      const kept = ch === 'y' ? S.ymem[tile][a] !== null : (ch === 'x' ? fx.sx : fx.sw)[tile * 16 + a];
      const x = horiz ? x0 + 7 * a : x0, y = horiz ? y0 : y0 + 7 * a, w = horiz ? 6 : 11, h = horiz ? 11 : 6;
      c.globalAlpha = 1; c.fillStyle = col['line-2']; c.fillRect(x, y, w, h);
      if (!kept && g <= 0) continue;
      c.globalAlpha = Math.max(g, kept ? (ch === 'y' ? 0.7 : 0.3) : 0); c.fillStyle = col[ch]; c.fillRect(x, y, w, h);
    }
    c.globalAlpha = 1;
  }
  function drawScene(c, ts) {
    const big = scale >= 0.62, bound = K.claim ? K.claim.bound : 0;
    c.lineCap = 'butt';
    for (let r = 0; r < 4; r++) {                    // the lanes of a row, its X and Y ports and memories
      const y = RY0 + PY * r;
      c.globalAlpha = 0.4; c.lineWidth = 1.6;
      for (const [ch, dy, x0, x1] of [['x', -14, 100, rx(3)], ['x', 0, 100, rx(3)], ['y', 14, rx(0), 840]]) {
        c.strokeStyle = col[ch]; c.beginPath(); c.moveTo(x0, y + dy); c.lineTo(x1, y + dy); c.stroke();
      }
      c.globalAlpha = 1;
      for (let k = 0; k < 4; k++) {
        cells(c, ts, 'x', 18 + 12 * k, y - 63, 4 * r + k, false);
        cells(c, ts, 'y', 898 + 12 * k, y - 42, 4 * r + k, false);
      }
      const gx = glow(ts, fx.xp[r]), gy = glow(ts, fx.yp[r]), held = S.xh[r].v;
      box(c, 78, y - 26, 22, 38, held ? col.x : col['surface-2'], gx > 0 || held ? col.x : col['ink-3'],
        gx > 0 ? 2.4 : 1.2);
      box(c, 840, y + 2, 22, 24, col['surface-2'], gy > 0 ? col.y : col['ink-3'], gy > 0 ? 2.4 : 1.2);
    }
    for (let k = 0; k < 4; k++) {                    // the lanes of a column, its W port and memory
      const x = RX0 + PX * k;
      c.globalAlpha = 0.4; c.lineWidth = 1.6; c.strokeStyle = col.w;
      for (const dx of [-9, 9]) { c.beginPath(); c.moveTo(x + dx, 92); c.lineTo(x + dx, ry(12)); c.stroke(); }
      c.globalAlpha = 1;
      for (let r = 0; r < 4; r++) cells(c, ts, 'w', x - 56, 12 + 12 * r, 4 * r + k, true);
      const gw = glow(ts, fx.wp[k]), held = S.wh[k].v;
      box(c, x - 22, 70, 44, 22, held ? col.w : col['surface-2'], gw > 0 || held ? col.w : col['ink-3'],
        gw > 0 ? 2.4 : 1.2);
    }
    const lab = `600 ${big ? 15 : 22}px ${DISP}`, note = `400 13px ${SANS}`;
    text(c, 'X', 18, ry(0) - 76, lab, col.x); text(c, 'Y', 898, ry(0) - 55, lab, col.y);
    text(c, 'W', big ? 66 : 104, 36, lab, col.w);
    if (big) {
      text(c, 'memory', 31, ry(0) - 76, note, col['ink-3']); text(c, 'memory', 911, ry(0) - 55, note, col['ink-3']);
      text(c, 'memory', 82, 36, note, col['ink-3']);
    }
    for (let i = 0; i < 16; i++) {
      const x = rx(i), y = ry(i), T = S.mon.tile[i], V = frames(i), d = V.rests ? V.worst : -1;
      const late = bound && V.longest > bound;
      c.strokeStyle = col['ink-3']; c.lineWidth = 1.4;
      c.beginPath(); c.moveTo(x + 28, y + 26.6); c.lineTo(x + 48.4, y + 46); c.stroke();
      box(c, x - 28, y - 28, 56, 56, col['surface-2'], col['ink-2'], 1.4);
      if (big) text(c, 'router', x, y - 17, `500 10px ${MONO}`, col['ink-3'], 'center');
      const cx = x + 36, cy = y + 46, W = 92, H = 64;
      box(c, cx, cy, W, H, d >= 0 ? (late ? col.surface : col.pale) : col.surface, late ? col.bad : col['ink-2'],
        late ? 2.4 : 1.4);
      c.fillStyle = col['line-2']; c.fillRect(cx + 7, cy + H - 11, W - 14, 4);
      c.fillStyle = d >= 0 ? col.y : col.ink; c.fillRect(cx + 7, cy + H - 11, (W - 14) * Math.min(1, T.stored / 16), 4);
      if (big) {
        const f = S.fr[i], last = f >= 0 ? S.doneF[i][f] - S.startF[i][f] : 0;
        text(c, `${i >> 2},${i & 3}` + (S.stream && f >= 0 ? ` · frame ${f + 1}/${S.F}` : ''), cx + 7, cy + 13,
          `500 11px ${MONO}`, col['ink-3']);
        text(c, f < 0 ? `starts at ${S.off[i]}` : d >= 0 ? `done ${last}`
          : S.t ? (T.stored > 16 ? `${T.stored} words` : `${T.stored}/16 words`) : 'core',
          cx + 7, cy + 31, `600 14px ${SANS}`,
          late ? col.bad : col.ink);
      }
      if (i === cfg.tile) {
        c.strokeStyle = col.ink; c.lineWidth = 1.6;
        c.setLineDash([7, 5]); c.strokeRect(x - 37, y - 37, 174, 156); c.setLineDash([]);
      }
    }
  }
  function drawFlights(c, f) {
    const r = Math.max(6, 2.6 / scale), lw = Math.max(2.2, 1.1 / scale), e = f * f * (3 - 2 * f);
    for (let pass = 0; pass < 2; pass++)             // the selected tile's words last, on top
      for (const m of flying) {
        const mine = m.owner === cfg.tile;
        if (!cfg[m.ch] || (cfg.dim && !mine) || mine !== (pass === 1)) continue;
        const x = m.from[0] + (m.to[0] - m.from[0]) * e, y = m.from[1] + (m.to[1] - m.from[1]) * e, cc = col[m.ch];
        const rr = mine ? r * 1.25 : r;
        c.lineWidth = lw; c.strokeStyle = cc; c.fillStyle = m.kind === 'q' ? col.surface : cc;
        c.beginPath();
        if (m.kind === 'w') { c.moveTo(x, y - rr); c.lineTo(x + rr, y); c.lineTo(x, y + rr); c.lineTo(x - rr, y); c.closePath(); }
        else c.arc(x, y, rr * 0.86, 0, 6.2832);
        c.fill(); c.stroke();
      }
  }
  function fit(cv, ctx, vw, vh) {
    const dpr = Math.min(window.devicePixelRatio || 1, 2.5), w = cv.clientWidth, h = cv.clientHeight;
    if (cv.width !== Math.round(w * dpr) || cv.height !== Math.round(h * dpr)) {
      cv.width = Math.round(w * dpr); cv.height = Math.round(h * dpr);
    }
    const s = w / vw;
    ctx.setTransform(dpr * s, 0, 0, dpr * (vh ? h / vh : s), 0, 0);
    return s;
  }
  function drawGrid(ts) {
    scale = fit(grid, gctx, VW, VH);
    gctx.clearRect(0, 0, VW, VH);
    drawScene(gctx, ts);
    drawFlights(gctx, frac);
  }
  const ROWS = [['X request', 1, 'x'], ['X word', 2, 'x'], ['W request', 4, 'w'], ['W word', 8, 'w'],
    ['Y offered', 16, 'y'], ['stage free', 32, 'y'], ['done', 64, 'ink']];
  function drawWave() {
    const w = wave.clientWidth, h = wave.clientHeight;
    fit(wave, wctx, w, h);
    const c = wctx, left = w < 520 ? 78 : 104, rh = (h - 10) / ROWS.length, cw = (w - left - 8) / HN;
    c.clearRect(0, 0, w, h);
    const H = hist[cfg.tile], n = Math.min(S.t, HN);
    ROWS.forEach(([name, bit, ck], k) => {
      const y0 = 6 + rh * k, hi = y0 + 3, lo = y0 + rh - 5;
      text(c, name, 4, (hi + lo) / 2, `500 12px ${SANS}`, col['ink-2']);
      c.strokeStyle = col['line-2']; c.lineWidth = 1; c.beginPath(); c.moveTo(left, lo + 0.5); c.lineTo(w - 8, lo + 0.5);
      c.stroke();
      c.strokeStyle = col[ck]; c.fillStyle = col[ck]; c.lineWidth = 1.6; c.beginPath();
      for (let j = 0; j < n; j++) {
        const v = H[(hpos - n + j + 2 * HN) % HN] & bit, x = left + (HN - n + j) * cw;
        if (v) { c.globalAlpha = 0.22; c.fillRect(x, hi, cw, lo - hi); c.globalAlpha = 1; }
        const y = v ? hi : lo;
        if (j === 0) c.moveTo(x, y); else c.lineTo(x, y);
        c.lineTo(x + cw, y);
      }
      c.stroke();
    });
  }

  // ---- the numbers ----
  function meter(id, seen, bound, floor) {
    const t = $(id), top = Math.max(bound ? bound * 1.15 : 0, seen * 1.02, floor);
    t.className = 'track' + (bound ? (seen > bound ? ' over' : '') : ' plain');
    t.firstElementChild.style.width = (100 * seen / top).toFixed(1) + '%';
    const u = t.lastElementChild;
    u.hidden = !bound;
    if (bound) u.style.left = `calc(${(100 * bound / top).toFixed(1)}% - 1px)`;
  }
  function showNumbers() {
    const M = S.mon, bound = K.claim ? K.claim.bound : 0, bs = K.bs || 0;
    const words = 256 * S.F, view = Array.from({ length: 16 }, (_, i) => frames(i));
    const nd = S.doneF.reduce((n, d) => n + d.filter(x => x >= 0).length, 0);
    const slow = Math.max(...view.map(v => v.longest));
    $('st-cycle').textContent = S.t; $('st-done').textContent = nd + '/' + 16 * S.F;
    $('m-win').textContent = bs ? `${M.window} of ${bs} cycles` : `${M.window} cycles`;
    meter('t-win', M.window, bs, 16);
    $('m-done').textContent = bound ? `${slow} of ${bound} cycles` : `${slow} cycles`;
    meter('t-done', slow, bound, 400);
    // The result is judged at each tile's first done, as the core's contract states it. What is stored on the way
    // and what the memory holds when the run ends are shown beside it.
    const pill = $('v-pill'), bad = M.nerr > 0, more = [];
    let cls = 'idle', txt = 'not started', note = '';
    if (S.t > 0) { cls = 'idle'; txt = playing ? 'running' : 'paused'; }
    if (bound && (slow > bound || M.window > bs)) {
      cls = 'bad'; txt = K.proved ? 'bound exceeded' : 'later than in simulation';
    }
    if (S.right >= 0) note = `${S.right} of ${words} result words correct at done`;
    if (M.wrongStored) more.push(`${M.wrongStored} wrong words stored on the way`);
    if (M.after) more.push(`${M.after} requests and writes after done`);
    if (S.finished) {
      if (S.verified >= 0 && S.verified < words) more.push(`${S.verified} of ${words} words still right at the end`);
      if (S.missed) {
        cls = 'bad'; txt = 'schedule broken';
        note = `tile ${S.missed.tile >> 2},${S.missed.tile & 3} was not done when ` + (S.missed.input
          ? `the X of its frame ${S.missed.frame + 1} arrived` : `its frame ${S.missed.frame + 1} was to start`) +
          ` in cycle ${S.missed.at}`;
      } else if (bad) { cls = 'bad'; txt = S.right < words ? 'wrong results' : 'contract broken'; }
      else if (S.verified < words) { cls = 'warn'; txt = 'result overwritten after done'; }
      else if (bound && slow <= bound && M.window <= bs) {
        cls = K.proved ? 'good' : 'warn'; txt = K.proved ? 'bound kept' : 'no proved bound';
      } else if (!bound) {
        cls = 'warn'; txt = 'no bound to keep';
        if (slow > K.tight.bound) note = `${slow - K.tight.bound} cycles past the core's bound of ${K.tight.bound}`;
      }
    } else if (S.t >= limit) { cls = 'bad'; txt = 'not finished'; note = `stopped after ${limit} cycles`; }
    pill.className = 'pill ' + cls; pill.textContent = txt; $('v-note').textContent = note;
    $('v-more').textContent = more.join(' · ');
    $('verdict').className = 'card verdict' + (cls === 'bad' ? ' broken' : K.proved ? '' : ' open');

    // every tile's frames on one time axis: the whole schedule, or for one frame the bound with some room
    const top = S.stream ? Math.max(...S.off) + S.F * S.P : Math.max(bound * 1.08, slow * 1.04, 300);
    const rows = $('tiles').children, pct = v => (100 * v / top).toFixed(2) + '%';
    $('tiles-scale').textContent = `0 to ${Math.round(top)} cycles`;
    for (let i = 0; i < 16; i++) {
      const tr = rows[i * 3 + (i >> 2) + 1], kids = tr.children;
      rows[i * 3 + (i >> 2)].className = 'lab' + (i === cfg.tile ? ' sel' : '');
      tr.className = 'track' + (bound ? '' : ' plain');
      for (let f = 0; f < S.F; f++) {
        const s = S.startF[i][f], d = S.doneF[i][f], seg = kids[f], mark = kids[S.F + f];
        const dur = s < 0 ? 0 : (d >= 0 ? d : S.t) - s, plan = S.stream ? S.off[i] + f * S.P : 0;
        seg.style.left = pct(Math.max(s, 0)); seg.style.width = pct(dur); seg.style.opacity = d >= 0 ? 1 : 0.45;
        seg.className = bound && dur > bound ? 'late' : '';
        mark.hidden = !bound;
        if (bound) mark.style.left = `calc(${pct(plan + bound)} - 1px)`;
      }
      rows[i * 3 + (i >> 2) + 2].textContent = view[i].worst >= 0 ? view[i].worst : '';
    }
    $('m-errs').innerHTML = M.errors.slice(0, 4).map(e =>
      `<li>cycle ${e.t}, tile ${e.tile >> 2},${e.tile & 3}: ${e.msg}</li>`).join('') +
      (M.nerr > 4 ? `<li>and ${M.nerr - 4} more</li>` : '');

    const i = cfg.tile, T = M.tile[i], d = S.doneAt[i], fr = S.fr[i];
    const perFrame = !S.stream ? '' : S.doneF[i].map((x, f) => `<dt>Frame ${f + 1}</dt><dd>` +
      (S.startF[i][f] < 0 ? 'starts in cycle ' + (S.off[i] + f * S.P)
        : x < 0 ? 'running since cycle ' + S.startF[i][f]
          : `${x - S.startF[i][f]} cycles from ${S.startF[i][f]}, ${S.rightF[i][f]} of 16 right`) + `</dd>`).join('');
    $('insp').innerHTML = (S.stream
      ? `<dt>State</dt><dd>${fr < 0 ? 'held in reset' : S.run[i] ? 'working on frame ' + (fr + 1)
        : d >= 0 ? 'all frames done' : 'done, held in reset'}</dd>` + perFrame
      : `<dt>State</dt><dd>${d >= 0 ? 'done after ' + d + ' cycles' : S.t ? 'working' : 'not started'}</dd>`) +
      `<dt>Longest wait for service</dt><dd>${T.window} cycles</dd>` +
      `<dt>Words read, X and W</dt><dd>${T.reads}</dd>` +
      `<dt>Words of Y stored</dt><dd>${T.stored > 16 ? T.stored + ', 16 needed' : T.stored + ' of 16'}</dd>` +
      (S.stream ? '' : `<dt>Result words right at done</dt><dd>` +
        `${S.rightAtDone[i] >= 0 ? S.rightAtDone[i] + ' of 16' : ''}</dd>`) +
      `<dt>Requests and writes after done</dt><dd>${cfg.quiet ? 'cut off' : T.after}</dd>` +
      `<dt>Links to its ports</dt><dd>X ${(i & 3) + 1} · W ${(i >> 2) + 1} · Y ${4 - (i & 3)}</dd>`;
    const ym = $('ymat').children, y = S.ymem[i];
    for (let a = 0; a < 16; a++) for (let e = 0; e < 4; e++) {
      const cell = ym[(a >> 1) * 8 + (a & 1) * 4 + e];
      if (y[a] === null) { cell.textContent = ''; cell.className = ''; continue; }
      const v = Math.floor(y[a] / Math.pow(2048, e)) % 2048;
      cell.textContent = v >= 1024 ? v - 2048 : v; cell.className = 'on';
    }
    $('wave-tile').textContent = `(${i >> 2}, ${i & 3})`;
    $('btn-run').textContent = playing ? 'Pause' : over() ? 'Run again' : 'Run';
  }

  // ---- the loop ----
  const cps = () => Math.max(2, Math.round(1.5 * Math.pow(1.065, cfg.speed)));
  function frame(ts) {
    const dt = Math.min(0.1, (ts - last) / 1000) || 0;
    last = ts;
    if (playing) {
      clock += dt * 1000; acc += dt * cps();
      let n = Math.min(60, Math.floor(acc));
      acc -= Math.floor(acc);
      if (n > 0) {
        while (n-- > 0 && !over()) advance();
        flying = flights();
      }
      frac = cps() > 40 || reduced ? 1 : acc;
      if (over()) { playing = false; frac = 1; uiDirty = true; }
      dirty = true;
    } else if (clock - 700 < Math.max(...fx.xp, ...fx.wp, ...fx.yp)) { clock += dt * 1000; dirty = true; }
    if (dirty) { drawGrid(clock); drawWave(); dirty = false; }
    if (uiDirty) { showNumbers(); uiDirty = false; }
    requestAnimationFrame(frame);
  }

  // ---- controls ----
  function setup() {
    const opts = list => list.map(d => `<option value="${d.id}">${d.label}</option>`).join('');
    $('core').innerHTML = [['lean', 'Admitted with a Lean proof'], ['sim', 'Admitted by simulation, no proof']].map(
      ([k, name]) => `<optgroup label="${name}">${opts(D.cores.filter(c => c.track === k))}</optgroup>`).join('');
    $('router').innerHTML = opts(D.routers);
    $('core').value = cfg.core; $('router').value = cfg.router;
    const quietFor = () => { cfg.quiet = D.cores.find(c => c.id === cfg.core).quiet; $('quiet').checked = cfg.quiet; };
    quietFor();
    $('tile').innerHTML = Array.from({ length: 16 }, (_, i) =>
      `<option value="${i}">row ${i >> 2}, column ${i & 3}</option>`).join('');
    $('tile').value = cfg.tile;
    let h = '';
    for (let i = 0; i < 16; i++) {
      if (i && i % 4 === 0) h += '<span class="gap"></span>';
      h += `<span class="lab">${i >> 2},${i & 3}</span><span class="track"><i></i><u></u></span><span class="val"></span>`;
    }
    $('tiles').innerHTML = h;
    $('offs').innerHTML += Array.from({ length: 16 }, (_, i) => `<input id="off${i}" type="number" min="0" step="1" ` +
      `value="0" inputmode="numeric" aria-label="Start cycle of tile ${i >> 2},${i & 3}">`).join('');
    $('ymat').innerHTML = '<span></span>'.repeat(64);
    $('fine').innerHTML = [
      `Checked as one Lean theorem for the whole array, for exactly these two circuits: ` + D.theorems.map(t =>
        `core ${t.core} behind router ${t.router} (${t.bound} cycles)`).join('; ') + `. For the other pairs the ` +
        `bound shown follows from the two separate proofs by the same argument.`,
      `A bound proved for service within 20 also holds for service within 10, which is why a core can carry two ` +
        `bounds: the second one is a new, tighter proof for the same circuit.`,
      `The bounds are worst cases over every memory side the contract allows. A run here is one such memory side, ` +
        `so a tile usually finishes earlier than its bound, and a simulation can never show that the bound holds.`,
      `The proofs hold for every start value of the registers that have no reset. Random start values draws ` +
        `others than zero.`,
      `A result is judged as the core's contract states it: the memory that the core's writes leave at its first ` +
        `done cycle. A core may write a word more than once, and nothing after done is part of its contract. The ` +
        `routers are checked separately: a memory stores exactly the words a core handed over, in that order.`,
      `Silent after done cuts a core off from the network from its first done cycle on, so the stored result ` +
        `stays. It is switched on when you pick a core that keeps sending after done: of these designs ` +
        (D.cores.filter(c => c.quiet).map(c => c.id).join(', ') || 'none') + `.`,
      `A core admitted by simulation has no proof. Its bound is the longest run of its gate's testbench, and a ` +
        `memory side the testbench did not try can take longer.`,
      `No bound is proved here for a router with jitter in front of a core that assumes service within 10: the ` +
        `proved routers for jitter reach 14.`,
      `Streaming keeps the hardware as it is. Only the harness changes: it holds a core in reset outside its ` +
        `frames, hands it a new X, and gives each result a memory slot. A core never learns which frame it is on; ` +
        `it reads and writes its 16 words, and the memory port picks the slot.`,
      `A core that is held in reset keeps its clock, so its registers without reset carry into the next frame ` +
        `what the last one left. The proofs hold for every such start value. A simulation from zeros does not ` +
        `show that.`,
      `A router may hand a core a word that the memory held up to k cycles earlier. Its contract allows k up to ` +
        `${Bs}. The routers here are proved for less, k = ` +
        [...new Set(D.routers.filter(x => x.k != null).map(x => x.k))].sort((a, b) => a - b).join(' or ') +
        `: the longest way from a memory port to a core. X ahead sets how many cycles before a frame's start ` +
        `its X is in the memory, from the chosen router's k up to ${Bs}, which is enough for every router that ` +
        `keeps the contract. That falls into the time the last frame drains, so the period is not longer for it. ` +
        `A tile that is not done when the X of its next frame arrives would mix two inputs, and the run ends.`,
      `The streaming theorem is a Lean proof for the array with a sequencer per tile: any core and router that ` +
        `keep their contracts, any start cycle per tile, any number of frames, a period of at least ${Bc} + ` +
        `2 · ${Bs}. It is stated once, for any network between the tiles and the memories that keeps the router ` +
        `contract. Ports that answer after 1 cycle and ports with jitter are two such networks, so it holds for ` +
        `both, whatever the ports choose. Its sequencer is a model written in Lean, not this page's.`,
      `With a fixed schedule the period has to cover the worst case, which only a proved bound gives. The array ` +
        `usually finishes a frame well before it, so the bound reads as a guaranteed rate and not as the time a ` +
        `frame takes.`].map(x => `<li>${x}</li>`).join('');
    const C = D.checks;
    $('prov').innerHTML = [
      `The cores and routers are the stored circuits an agent wrote and a gate admitted. Each is a ` +
        `<a href="https://github.com/huawei-csl/spire-hdl">Spire HDL</a> design, and its JavaScript is generated ` +
        `automatically from the same Spire netlist that gives its Verilog and its Lean model. None was rewritten ` +
        `by hand.`,
      `Each generated model was compared with Spire's own simulator on ${num(C.moduleCycles, 0)} random cycles: ` +
        `every output and every register in every cycle, for all ${C.modules} designs.`,
      `The array around them, that is the links, the memory ports and the register stage, is written by hand ` +
        `after the benchmark's testbench. It was compared with a Verilog simulation of the same run, with every ` +
        `core paired with every router: ${C.arrayRuns} runs, ${num(C.arrayCycles, 0)} cycles, every link and ` +
        `every core signal identical in every cycle. ${C.quietRuns} of these runs are with Silent after done and ` +
        `${C.streamRuns} follow a streaming schedule.`,
      `Waits and completion times are measured at the cores' own ports. Bounds, areas and delays are read from ` +
        `the stored designs' records.`].map(x => `<li>${x}</li>`).join('');

    const pick = (id, key, f) => $(id).addEventListener('change', e => { cfg[key] = f(e.target); playing = false; reset(); });
    $('core').addEventListener('change', e => { cfg.core = e.target.value; quietFor(); playing = false; reset(); });
    pick('router', 'router', t => t.value); pick('quiet', 'quiet', t => t.checked);
    pick('ports', 'ports', t => +t.value); pick('rstart', 'rstart', t => t.checked);
    const whole = (t, lo, hi) => Math.max(lo, Math.min(hi, Math.floor(+t.value) || 0));
    $('sched').addEventListener('change', e => {
      if (e.target.value === 'custom') cfg.offs = cfg.sched === 'once' || cfg.sched === 'custom' ? cfg.offs : offsets();
      else if (e.target.value === 'once') quietFor();
      cfg.sched = e.target.value; playing = false; reset();
    });
    pick('frames', 'frames', t => whole(t, 1, 3));
    $('period').addEventListener('change', e => {   // nothing below the shortest period is accepted
      cfg.period = whole(e.target, minPeriod(), 99999); cfg.periodAuto = false; playing = false; reset();
    });
    $('lead').addEventListener('change', e => {     // from the router's proved k to its service bound
      const [lo, hi] = leadRange();
      cfg.lead = whole(e.target, lo, hi); cfg.leadAuto = false; playing = false; reset();
    });
    $('stagger').addEventListener('change', e => {
      cfg.stagger = whole(e.target, 0, 99999); cfg.staggerAuto = false; playing = false; reset();
    });
    for (let i = 0; i < 16; i++) $('off' + i).addEventListener('change', e => {
      cfg.offs[i] = whole(e.target, 0, 99999); playing = false; reset();
    });
    pick('seed', 'seed', t => Math.max(1, Math.min(999999, Math.floor(+t.value) || 1)));
    $('btn-seed').addEventListener('click', () => {
      cfg.seed = 1 + Math.floor(Math.random() * 999999); $('seed').value = cfg.seed; playing = false; reset();
    });
    const run = () => { if (over()) reset(); playing = !playing; uiDirty = true; };
    const step = () => { playing = false; if (!over()) { advance(); flying = flights(); frac = 1; dirty = true; } };
    $('btn-run').addEventListener('click', run);
    $('btn-step').addEventListener('click', step);
    $('btn-finish').addEventListener('click', finish);
    $('btn-reset').addEventListener('click', () => { playing = false; reset(); });
    const sp = () => { cfg.speed = +$('speed').value; $('speed-out').textContent = cps() + ' cycles/s'; };
    $('speed').addEventListener('input', sp); sp();
    for (const [id, key] of [['show-x', 'x'], ['show-w', 'w'], ['show-y', 'y'], ['dim', 'dim']])
      $(id).addEventListener('change', e => { cfg[key] = e.target.checked; dirty = true; });
    const sel = i => { cfg.tile = i; $('tile').value = i; dirty = uiDirty = true; };
    $('tile').addEventListener('change', e => sel(+e.target.value));
    grid.addEventListener('click', e => {
      const b = grid.getBoundingClientRect(), x = (e.clientX - b.left) / b.width * VW, y = (e.clientY - b.top) / b.height * VH;
      const c = Math.round((x - RX0 - 45) / PX), r = Math.round((y - RY0 - 40) / PY);
      if (c >= 0 && c < 4 && r >= 0 && r < 4) sel(4 * r + c);
    });
    document.addEventListener('keydown', e => {
      if (e.target && /^(INPUT|SELECT|TEXTAREA|BUTTON)$/.test(e.target.tagName) && e.key !== '.') return;
      if (e.key === ' ') { e.preventDefault(); run(); }
      else if (e.key === '.') step();
      else if (e.key === 'f') finish();
      else if (e.key === 'r') { playing = false; reset(); }
    });
    addEventListener('resize', () => { dirty = true; });
    matchMedia('(prefers-color-scheme: dark)').addEventListener('change', readTheme);
    new MutationObserver(readTheme).observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme'] });
    if (document.fonts && document.fonts.ready) document.fonts.ready.then(() => { dirty = true; });
  }

  readTheme(); setup(); reset();
  requestAnimationFrame(frame);
})();
