// Run the page's script against a stand-in for the browser, to catch errors before publishing.
// usage: node experiments/simulator/smoke.js build/simulator/index.html
const fs = require('fs');
const html = fs.readFileSync(process.argv[2], 'utf8');
const script = html.slice(html.lastIndexOf('<script>') + 8, html.lastIndexOf('</script>'));
const ids = [...html.matchAll(/id="([^"]+)"/g)].map(m => m[1]);
const any = () => new Proxy(function () {}, { get: (t, k) => (k === Symbol.toPrimitive ? () => 0 : any()), apply: () => any(), set: () => true });
const handlers = {};
function el(id) {
  const kids = [];
  const e = { id, style: {}, className: '', textContent: '', value: '', checked: false, hidden: false, tagName: 'DIV',
    clientWidth: 900, clientHeight: id === 'wave' ? 170 : 754, width: 0, height: 0, children: kids,
    addEventListener: (ev, f) => { handlers[id + ':' + ev] = f; }, getContext: () => any(),
    getBoundingClientRect: () => ({ left: 0, top: 0, width: 900, height: 754 }),
    get firstElementChild() { return kids[0]; }, get lastElementChild() { return kids[kids.length - 1]; } };
  let inner = '';
  Object.defineProperty(e, 'innerHTML', { get: () => inner, set: v => {
    inner = v; kids.length = 0;
    const n = (v.match(/<(span|option|li|i|u)\b/g) || []).length;
    if (id === 'tiles') {                               // lab, track (with two children), val per tile, and gaps
      for (const m of v.matchAll(/<span class="(lab|track|val|gap)"/g)) {
        const k = el(id + '.' + m[1]);
        if (m[1] === 'track') k.children.push(el('i'), el('u'));
        kids.push(k);
      }
    } else for (let k = 0; k < n; k++) kids.push(el(id + '.' + k));
  } });
  return e;
}
const els = {};
for (const id of ids) els[id] = el(id);
for (const id of ['t-win', 't-done']) els[id].children.push(el('i'), el('u'));
for (let i = 0; i < 16; i++) els['off' + i] = el('off' + i);   // the page's script creates these
let raf = null;
globalThis.document = { getElementById: id => { if (!els[id]) throw new Error('no element ' + id); return els[id]; },
  documentElement: {}, addEventListener: (ev, f) => { handlers['doc:' + ev] = f; }, fonts: { ready: Promise.resolve() } };
globalThis.matchMedia = () => ({ matches: false, addEventListener() {} });
globalThis.getComputedStyle = () => ({ getPropertyValue: () => '#123456' });
globalThis.MutationObserver = class { observe() {} };
globalThis.requestAnimationFrame = f => { raf = f; };
globalThis.addEventListener = () => {};
globalThis.window = { devicePixelRatio: 2 };
(0, eval)(script);
let ts = 0;
const frames = n => { for (let k = 0; k < n; k++) { ts += 16; const f = raf; raf = null; f(ts); } };
frames(3);
console.log('idle   |', els['v-head'].textContent || els['v-head'].innerHTML, '|', els['v-pill'].textContent);
handlers['btn-run:click'](); frames(120);
console.log('running|', 'cycle', els['st-cycle'].textContent, '| done', els['st-done'].textContent, '|', els['m-win'].textContent, '|', els['v-pill'].textContent);
handlers['btn-step:click'](); frames(2);
handlers['btn-finish:click'](); frames(2);
console.log('finish |', els['m-done'].textContent, '|', els['m-win'].textContent, '|', els['v-pill'].textContent, '|', els['v-note'].textContent);
const pick = (id, v) => { els[id].value = v; handlers[id + ':change']({ target: els[id] }); };
for (const [c, r, p] of [['58d7842754', 'f0db778f4d', '0'], ['ab81033cb0', '2382fcf839', '0'], ['2dc18ae827', 'f0db778f4d', '0'],
  ['2dc18ae827', '2382fcf839', '2'], ['63b6b55d79', '774ac231a4', '3'], ['2dc18ae827', '8d9edd0a85', '0']]) {
  pick('core', c); pick('router', r); pick('ports', p); frames(1);
  handlers['btn-finish:click'](); frames(2);
  console.log(c, r, 'ports', p, '|', els['v-head'].textContent || els['v-head'].innerHTML, '|', els['m-done'].textContent, '|', els['m-win'].textContent, '|', els['v-pill'].textContent, '|', els['v-note'].textContent);
}
// a core admitted by simulation that keeps sending after done: cut off by default, then as it is
const line = () => [els['m-done'].textContent, els['v-pill'].textContent, els['v-note'].textContent, els['v-more'].textContent].join(' | ');
for (const c of ['a030db515d', 'adc0b97d4d', '9599855206']) {
  pick('core', c); pick('router', '2382fcf839'); pick('ports', '0'); frames(1);
  handlers['btn-finish:click'](); frames(2);
  console.log(c, 'silent after done', els['quiet'].checked, '|', els['v-head'].textContent, '|', line());
  if (!els['quiet'].checked) continue;
  els['quiet'].checked = false; handlers['quiet:change']({ target: els['quiet'] }); handlers['btn-finish:click'](); frames(2);
  console.log(c, 'silent after done', els['quiet'].checked, '|', line());
}
// streaming: the presets, own start cycles, a period below the shortest one, a core without a proved bound
pick('core', '2dc18ae827'); pick('router', '8d9edd0a85');
const stream = what => {
  handlers['btn-finish:click'](); frames(2);
  console.log('streaming', what, '| period', els['period'].value, 'step', els['stagger'].value, 'X ahead',
    els['lead'].value, '| cycle',
    els['st-cycle'].textContent, '| frames done', els['st-done'].textContent, '|', line());
};
for (const k of ['row', 'col', 'diag']) { pick('sched', k); frames(1); stream(k); }
pick('lead', '5'); stream('diag, X 5 cycles ahead'); pick('lead', '2'); stream('diag, X 2 cycles ahead asked');
pick('lead', '10');
pick('sched', 'custom'); pick('off5', '700'); stream('custom, tile 1,1 at 700');
pick('sched', 'row'); pick('period', '100'); stream('row, period 100 asked');
pick('frames', '2'); pick('stagger', '10'); stream('row, 2 frames, step 10');
pick('core', 'a030db515d'); pick('router', '2382fcf839'); stream('row, simulation core');
pick('core', '2dc18ae827'); pick('router', 'f0db778f4d'); stream('row, pair without a bound');
// ports with jitter behind a router proved for them: the pair the streaming theorem is checked for
pick('core', 'ab81033cb0'); pick('router', '774ac231a4'); pick('period', '973');
for (const p of ['3', '2', '1', '0']) {
  pick('ports', p); stream('row, jitter pair, ports ' + p);
  console.log('   ', (els['v-claim'].innerHTML.match(/Checked as one Lean theorem for this pair/g) || []).length,
    'theorem statements in the verdict');
}
pick('ports', '0');
pick('sched', 'once'); pick('router', '8d9edd0a85'); frames(1);
els['rstart'].checked = true; handlers['rstart:change']({ target: els['rstart'] }); handlers['btn-finish:click'](); frames(2);
console.log('random start values |', els['m-done'].textContent, '|', els['v-pill'].textContent, '|', els['v-note'].textContent);
handlers['grid:click']({ clientX: 300, clientY: 300 }); handlers['doc:keydown']({ key: 'r', target: null }); frames(2);
console.log('smoke test passed');
