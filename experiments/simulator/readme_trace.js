// Export the exact state of the checked-in browser simulator for README animations.
// Run from the repo root: node experiments/simulator/readme_trace.js > /tmp/optilean-trace.json
'use strict';
const fs = require('fs');
const crypto = require('crypto');
const vm = require('vm');
const path = require('path');
const root = path.resolve(__dirname, '../..');
const html = fs.readFileSync(path.join(root, 'docs/index.html'), 'utf8');
const harness = fs.readFileSync(path.join(__dirname, 'harness.js'), 'utf8');
const start = html.indexOf('const OPTILEAN = Object.assign(');
const end = html.indexOf(harness, start) + harness.length;
if (start < 0 || end < harness.length) throw Error('Generated simulation not found');
const script = html.slice(start, end);
const expected = /CHECKED_SIMULATION = "([0-9a-f]+)"/.exec(fs.readFileSync(path.join(__dirname, 'build_page.py'), 'utf8'))[1];
if (crypto.createHash('sha256').update(script).digest('hex') !== expected)
  throw Error('Generated simulation does not match the checked hash');
const { D, sim } = vm.runInNewContext(script + '\n;({ D: OPTILEAN, sim: ArraySim })');
const core = D.start.core, router = D.start.router;
const s = sim.create({core: D.designs[core], router: D.designs[router], seed: 1, jitter: 0, start: 0, quiet: false});
const trace = [];
function snapshot() {
  const channels = {};
  for (const k of ['xq', 'xr', 'wq', 'wr', 'yw']) channels[k] = s[k].map(f => f.v ? [f.h, f.a, f.d] : null);
  trace.push({t:s.t, channels, stage:s.st.map(v=>({...v})), done:s.doneAt.slice(),
    words:s.ymem.map((m,i)=>m.map((v,a)=>v===s.yexp[i][a]?1:v===null?0:-1)),
    window:s.mon.window, errors:s.mon.nerr, stored:s.stored});
}
snapshot();
while (!s.finished && s.t < 8000) { sim.step(s); snapshot(); }
if (!s.finished || s.mon.nerr || s.verified !== 256 || s.allDone > 494 || s.mon.window > 10)
  throw Error('Unexpected result for default configuration');
console.log(JSON.stringify({core, router, seed:1, bound:494, serviceBound:10,
  allDone:s.allDone, lastStore:s.lastStore, end:s.t, verified:s.verified,
  counts:{reads:s.mon.reads,writes:s.mon.writes,window:s.mon.window},trace}));
