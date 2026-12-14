// Interactive figures 1-5 (inline SVG). Colors: red = beta / repeated remainder, blue = conjugates.
var NS = "http://www.w3.org/2000/svg";
function S(tag, attrs, parent, text) {
  var e = document.createElementNS(NS, tag);
  for (var k in attrs) e.setAttribute(k, attrs[k]);
  if (text != null) e.textContent = text;
  if (parent) parent.appendChild(e);
  return e;
}
function H(html) { var d = document.createElement("div"); d.innerHTML = html; return d.firstElementChild; }
function fmt(v, n) { return (Math.abs(v) < 5e-5 ? 0 : v).toFixed(n == null ? 4 : n); }
function cfmt(z) { return fmt(z[0]) + (Math.abs(z[1]) < 5e-5 ? "" : (z[1] < 0 ? " − " : " + ") + fmt(Math.abs(z[1])) + "i"); }
var finishers = []; // called before printing so figures show their final state
window.addEventListener("beforeprint", function () { finishers.forEach(function (f) { f(); }); });

// ---------- Figure 1: long division remainders, left to right ----------
(function () {
  var root = document.getElementById("fig-remainder-app");
  var ctl = H('<div class="fig-controls">' +
    '<button type="button" data-p="1,7,10">1/7 (10진법)</button><button type="button" data-p="1,6,10">1/6 (10진법)</button>' +
    '<label>분수 <input type="number" id="ld-a" min="0" value="1" aria-label="분자"> / <input type="number" id="ld-n" min="1" max="999" value="7" aria-label="분모"></label>' +
    '<label>진법 <input type="number" id="ld-b" min="2" max="16" value="10" aria-label="진법"></label>' +
    '<button type="button" id="ld-set">적용</button></div>');
  var ctl2 = H('<div class="fig-controls"><button type="button" id="ld-next">다음 단계</button>' +
    '<button type="button" id="ld-play">자동 재생</button><button type="button" id="ld-reset">처음부터</button></div>');
  var note = H('<p class="fig-note" aria-live="polite"></p>');
  var svgWrap = document.createElement("div");
  root.append(ctl, svgWrap, note, ctl2);
  var DIG = "0123456789ABCDEF", CAP = 30, PER_ROW = 8, BW = 46, GAP = 40, ROWH = 110, X0 = 30;
  var st, timer = null;

  function compute(a, n, b) {
    var rs = [a % n], ds = [], first = new Map([[a % n, 0]]), rep = null;
    while (rs.length < CAP + 1) {
      var r = rs[rs.length - 1], d = Math.floor(b * r / n), r2 = b * r - n * d;
      ds.push(d); rs.push(r2);
      if (first.has(r2)) { rep = first.get(r2); break; }
      first.set(r2, rs.length - 1);
    }
    return { a: a, n: n, b: b, rs: rs, ds: ds, rep: rep, shown: rs.length };
  }
  function draw() {
    var total = st.rs.length, shown = st.shown, done = shown === total;
    var rows = Math.floor((Math.min(total, CAP + 1) - 1) / PER_ROW) + 1;
    var W = X0 * 2 + PER_ROW * (BW + GAP), Hh = rows * ROWH + 40;
    var cols = Math.min(total, PER_ROW), rowW = cols * BW + (cols - 1) * GAP, startX = (W - rowW) / 2;
    function pos(i) { return [startX + (i % PER_ROW) * (BW + GAP), 30 + Math.floor(i / PER_ROW) * ROWH]; }
    var svg = S("svg", { viewBox: "0 0 " + W + " " + Hh, role: "img", "aria-label": st.a + "/" + st.n + "의 나머지 흐름" });
    S("defs", {}, svg).innerHTML = '<marker id="ah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0L10,5L0,10z" fill="#333"/></marker>' +
      '<marker id="ahr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0L10,5L0,10z" fill="#c62828"/></marker>';
    for (var i = 0; i < shown; i++) {
      var p = pos(i), isRep = done && st.rep != null && (i === st.rep || i === total - 1);
      S("rect", { x: p[0], y: p[1], width: BW, height: BW, rx: 4, class: "box" + (isRep ? " rep" : "") }, svg);
      S("text", { x: p[0] + BW / 2, y: p[1] + BW / 2, "text-anchor": "middle", "dominant-baseline": "central", "font-size": 17, fill: isRep ? "#c62828" : "#111" }, svg, st.rs[i].toString());
      S("text", { x: p[0] + BW / 2, y: p[1] - 6, "text-anchor": "middle", "font-size": 11, fill: "#777" }, svg, "r" + i);
      if (i > 0) {
        var q = pos(i - 1), dg = DIG[st.ds[i - 1]];
        if (q[1] === p[1]) {
          S("line", { x1: q[0] + BW + 3, y1: q[1] + BW / 2, x2: p[0] - 3, y2: p[1] + BW / 2, stroke: "#333", "stroke-width": 1.5, "marker-end": "url(#ah)" }, svg);
          S("text", { x: (q[0] + BW + p[0]) / 2, y: q[1] + BW / 2 - 7, "text-anchor": "middle", "font-size": 15, "font-weight": "bold", fill: "#1f4fbf" }, svg, dg);
        } else { // wrap: arrow from row end down to next row start
          var path = "M" + (q[0] + BW / 2) + "," + (q[1] + BW + 3) + " V" + (q[1] + BW + 22) + " H" + (p[0] - 18) + " V" + (p[1] + BW / 2) + " H" + (p[0] - 3);
          S("path", { d: path, fill: "none", stroke: "#333", "stroke-width": 1.5, "marker-end": "url(#ah)" }, svg);
          S("text", { x: q[0] + BW / 2 + 12, y: q[1] + BW + 18, "font-size": 15, "font-weight": "bold", fill: "#1f4fbf" }, svg, dg);
        }
      }
    }
    if (done && st.rep != null) { // right-angled return line: down, left, up
      var e = pos(total - 1), f = pos(st.rep), ybot = e[1] + BW + 34, d;
      if (e[1] === f[1]) d = "M" + (e[0] + BW / 2) + "," + (e[1] + BW + 2) + " V" + ybot + " H" + (f[0] + BW / 2) + " V" + (f[1] + BW + 4);
      else d = "M" + (e[0] + BW / 2) + "," + (e[1] + BW + 2) + " V" + ybot + " H" + (startX - 16) + " V" + (f[1] + BW / 2) + " H" + (f[0] - 4);
      var pl = S("path", { d: d, class: "return-line draw", "marker-end": "url(#ahr)" }, svg);
      var len = pl.getTotalLength ? 2000 : 0; pl.style.strokeDasharray = len; pl.style.strokeDashoffset = len;
    }
    if (done && st.rep == null) S("text", { x: pos(total - 1)[0] + BW + 10, y: pos(total - 1)[1] + BW / 2 + 6, "font-size": 20 }, svg, "…");
    svgWrap.replaceChildren(svg);
    // digits string
    var digs = st.ds.slice(0, shown - 1).map(function (x) { return DIG[x]; });
    var s = st.a + "/" + st.n + " = 0." + digs.join("") + "… (" + st.b + "진법)";
    if (done && st.rep != null) {
      var pre = digs.slice(0, st.rep).join(""), cyc = digs.slice(st.rep).join("");
      s = st.a + "/" + st.n + " = 0." + pre + "<span style='color:#c62828;font-weight:bold'>" + cyc + "</span>" + cyc + "… (" + st.b + "진법) — 다시 나온 나머지: " + st.rs[st.rep] +
        ", 반복 시작: " + (st.rep + 1) + "번째 자리, 반복 길이: " + (total - 1 - st.rep);
    } else if (done) s += " — " + CAP + "단계까지만 그림";
    note.innerHTML = s;
  }
  function set(a, n, b) { stop(); st = compute(a, n, b); draw(); }
  function next() { if (st.shown < st.rs.length) { st.shown++; draw(); } if (st.shown === st.rs.length) stop(); }
  function stop() { clearInterval(timer); timer = null; document.getElementById("ld-play").textContent = "자동 재생"; }
  function readWhole(id) {
    var value = document.getElementById(id).value.trim(), n = Number(value);
    return /^\+?\d+$/.test(value) && Number.isSafeInteger(n) ? n : NaN;
  }
  ctl.addEventListener("click", function (e) {
    var p = e.target.dataset.p;
    if (p) { p = p.split(",").map(Number); ["ld-a", "ld-n", "ld-b"].forEach(function (id, i) { document.getElementById(id).value = p[i]; }); set(p[0], p[1], p[2]); }
    if (e.target.id === "ld-set") {
      var a = readWhole("ld-a"), n = readWhole("ld-n"), b = readWhole("ld-b");
      if (!Number.isFinite(a) || !(n >= 1 && n <= 999) || !(b >= 2 && b <= 16)) {
        stop();
        note.textContent = "분자는 0 이상의 안전한 정수, 분모는 1~999, 진법은 2~16 사이의 정수로 입력하세요. 소수점과 지수 표기는 사용할 수 없습니다.";
        return;
      }
      set(a % n, n, b);
    }
  });
  document.getElementById("ld-next").onclick = next;
  document.getElementById("ld-reset").onclick = function () { stop(); st.shown = 1; draw(); };
  document.getElementById("ld-play").onclick = function () {
    if (timer) return stop();
    if (st.shown === st.rs.length) { st.shown = 1; draw(); }
    this.textContent = "멈춤"; timer = setInterval(next, 700);
  };
  finishers.push(function () { stop(); st.shown = st.rs.length; draw(); });
  set(1, 7, 10);
})();

// ---------- Figures 2 and 3 data ----------
var BASES = [
  { title: "(a) 피조 수: 황금비", poly: "$x^2-x-1$", cap: "켤레가 모두 원 안", beta: 1.6180339887, conj: [[-0.6180339887, 0]] },
  { title: "(b) 살렘 수", poly: "$x^4-x^3-x^2-x+1$", cap: "켤레가 원 안 또는 원 위", beta: 1.7220838057, conj: [[0.580691832, 0], [-0.6513878189, 0.7587449568], [-0.6513878189, -0.7587449568]] },
  { title: "(c) 둘 다 아님", poly: "$x^3-3x-1$", cap: "원 밖의 켤레가 있음", beta: 1.8793852416, conj: [[-0.3472963553, 0], [-1.5320888862, 0]] }
];
// From paper/figures/power_distance.csv (n = 1..40): golden, salem, neither.
var POWER_DIST = [
  [0.3820,0.2779,0.1206],[0.3820,0.0344,0.4679],[0.2361,0.1070,0.3618],[0.1459,0.2054,0.4757],[0.0902,0.1451,0.4466],
  [0.0557,0.0811,0.0651],[0.0344,0.0862,0.1847],[0.0213,0.3454,0.3581],[0.0132,0.1952,0.4889],[0.0081,0.3733,0.2590],
  [0.0050,0.0000,0.1751],[0.0031,0.2231,0.2660],[0.0019,0.4012,0.2663],[0.0012,0.2511,0.3772],[0.0007,0.1246,0.4670],
  [0.0005,0.3046,0.3980],[0.0003,0.0299,0.0239],[0.0002,0.0411,0.2730],[0.0001,0.4179,0.3264],[0.0001,0.1021,0.1573],
  [0.0000,0.4490,0.2936],[0.0000,0.0102,0.2017],[0.0000,0.1433,0.2764],[0.0000,0.4996,0.1013],[0.0000,0.2048,0.3724],
  [0.0000,0.1617,0.4196],[0.0000,0.4002,0.0158],[0.0000,0.0570,0.3688],[0.0000,0.0232,0.4669],[0.0000,0.4817,0.0906],
  [0.0000,0.0013,0.0320],[0.0000,0.4833,0.1952],[0.0000,0.0229,0.0053],[0.0000,0.0591,0.3823],[0.0000,0.4026,0.2112],
  [0.0000,0.1627,0.1416],[0.0000,0.2037,0.2514],[0.0000,0.4972,0.2133],[0.0000,0.1412,0.3872],[0.0000,0.0104,0.3885]
];
function cpow(z, n) { var r = Math.pow(Math.hypot(z[0], z[1]), n), t = Math.atan2(z[1], z[0]) * n; return [r * Math.cos(t), r * Math.sin(t)]; }

// ---------- Figure 2: complex planes with n-slider ----------
(function () {
  var root = document.getElementById("fig-conjugates-app");
  var row = H('<div style="display:flex;flex-wrap:wrap;justify-content:center;gap:.5rem"></div>');
  var U = 52, R = 2.3, SZ = 2 * R * U, movers = [];
  BASES.forEach(function (B, k) {
    var cell = H('<div style="text-align:center;flex:1 1 200px;max-width:240px"><div style="font-weight:bold;font-size:.95rem">' + B.title + '</div><div style="font-size:.85rem">' + B.poly + '</div></div>');
    var svg = S("svg", { viewBox: "0 0 " + SZ + " " + SZ, width: "100%", role: "img", "aria-label": B.title + " 의 근 위치" }, cell);
    var c = SZ / 2, X = function (v) { return c + v * U; }, Y = function (v) { return c - v * U; };
    S("line", { x1: 4, y1: c, x2: SZ - 4, y2: c, stroke: "#999" }, svg); S("line", { x1: c, y1: 4, x2: c, y2: SZ - 4, stroke: "#999" }, svg);
    S("text", { x: SZ - 22, y: c + 14, "font-size": 11, fill: "#666" }, svg, "Re"); S("text", { x: c + 5, y: 14, "font-size": 11, fill: "#666" }, svg, "Im");
    S("circle", { cx: c, cy: c, r: U, fill: "none", stroke: "#666", "stroke-dasharray": "5 4", "stroke-width": 1.5 }, svg);
    var info = H('<div class="fig-note" style="font-size:.82rem">점에 마우스를 올리면 값이 보인다</div>');
    function pt(z, cls, label) {
      var e = S("circle", { cx: X(z[0]), cy: Y(z[1]), r: 6, class: "pt " + cls, tabindex: 0, "aria-label": label + " = " + cfmt(z) }, svg);
      S("title", {}, e, label + " = " + cfmt(z));
      var showv = function () { info.textContent = label + " = " + cfmt(z) + " (크기 " + fmt(Math.hypot(z[0], z[1])) + ")"; };
      e.addEventListener("mouseenter", showv); e.addEventListener("focus", showv);
    }
    var pw = B.conj.map(function (z) {
      return { z: z, el: S("circle", { cx: c, cy: c, r: 5, class: "pt-pow" }, svg), lab: S("text", { "font-size": 10, fill: "#1f4fbf" }, svg) };
    });
    pt([B.beta, 0], "pt-beta", "β");
    B.conj.forEach(function (z) { pt(z, "pt-conj", "켤레"); });
    cell.appendChild(info);
    cell.appendChild(H('<div style="font-size:.88rem">' + B.cap + '</div>'));
    var dist = H('<div class="fig-note" style="font-weight:bold"></div>'); cell.appendChild(dist);
    row.appendChild(cell);
    movers.push(function (n) {
      pw.forEach(function (q) {
        var w = cpow(q.z, n), m = Math.hypot(w[0], w[1]), out = m > R - 0.15, s = out ? (R - 0.15) / m : 1;
        var px = w[0] * s * U, py = -w[1] * s * U;
        q.el.style.transform = "translate(" + px + "px," + py + "px)";
        q.el.setAttribute("aria-label", "켤레의 " + n + "제곱 = " + cfmt(w));
        q.lab.setAttribute("x", c + px + 7); q.lab.setAttribute("y", c + py - 7);
        q.lab.textContent = out ? "→ 밖으로 (크기 " + m.toExponential(1) + ")" : "";
      });
      dist.textContent = "β의 " + n + "제곱과 가장 가까운 정수의 거리: " + POWER_DIST[n - 1][k].toFixed(4);
    });
  });
  var ctl = H('<div class="fig-controls"><label for="cj-n">거듭제곱 n = <output id="cj-out">1</output></label>' +
    '<input type="range" id="cj-n" min="1" max="40" value="1" aria-label="거듭제곱 n"><button type="button" id="cj-play">재생</button></div>');
  root.append(row, ctl);
  root.appendChild(H('<p class="fig-note">속이 빈 파란 점 = 켤레의 $n$제곱. (a) 0으로 줄어든다 · (b) 원 위의 두 점은 원을 따라 돌기만 한다 · (c) 원 밖의 켤레는 점점 커진다.</p>'));
  var slider = ctl.querySelector("#cj-n"), out = ctl.querySelector("#cj-out"), timer = null;
  function upd() { var n = +slider.value; out.textContent = n; movers.forEach(function (m) { m(n); }); }
  slider.addEventListener("input", upd);
  ctl.querySelector("#cj-play").onclick = function () {
    var btn = this;
    if (timer) { clearInterval(timer); timer = null; btn.textContent = "재생"; return; }
    btn.textContent = "멈춤"; if (+slider.value >= 40) slider.value = 0;
    timer = setInterval(function () { slider.value = +slider.value + 1; upd(); if (+slider.value >= 40) { clearInterval(timer); timer = null; btn.textContent = "재생"; } }, 450);
  };
  upd();
  renderMath(root);
})();

// ---------- Figure 3: three stacked distance panels ----------
(function () {
  var root = document.getElementById("fig-powers-app");
  var W = 680, L = 60, Rr = 20, PH = 90, GAPY = 34, top = 24, n = 40;
  var Hh = top + 3 * PH + 2 * GAPY + 44;
  var svg = S("svg", { viewBox: "0 0 " + W + " " + Hh, role: "img", "aria-label": "세 진법에서 베타의 n제곱과 가장 가까운 정수 사이 거리" }, root);
  var X = function (i) { return L + (i - 1) * (W - L - Rr) / (n - 1); };
  var names = ["황금비 (피조 수)", "살렘 수 x⁴−x³−x²−x+1", "x³−3x−1 (둘 다 아님)"], colors = ["#1b7a3a", "#c62828", "#6b4fa0"];
  var info = H('<p class="fig-note">점에 마우스를 올리면 값이 보인다</p>');
  for (var k = 0; k < 3; k++) {
    var y0 = top + k * (PH + GAPY), Y = function (v) { return y0 + PH - v / 0.5 * PH; };
    S("rect", { x: L, y: y0, width: W - L - Rr, height: PH, fill: "#fafafa", stroke: "#ccc" }, svg);
    [0, 0.25, 0.5].forEach(function (v) {
      S("line", { x1: L, x2: W - Rr, y1: Y(v), y2: Y(v), stroke: "#e2e2e2" }, svg);
      S("text", { x: L - 6, y: Y(v) + 4, "text-anchor": "end", "font-size": 11, fill: "#666" }, svg, v.toString());
    });
    S("text", { x: L, y: y0 - 7, "font-size": 13, "font-weight": "bold", fill: colors[k] }, svg, names[k]);
    S("polyline", { points: POWER_DIST.map(function (r, i) { return X(i + 1) + "," + Y(r[k]); }).join(" "), fill: "none", stroke: colors[k], "stroke-width": 1.5, opacity: 0.7 }, svg);
    POWER_DIST.forEach(function (r, i) {
      var label = names[k] + ", n=" + (i + 1) + ": 거리 " + r[k].toFixed(4);
      var c = S("circle", { cx: X(i + 1), cy: Y(r[k]), r: 3.2, fill: colors[k], tabindex: -1 }, svg);
      S("title", {}, c, label);
      c.addEventListener("mouseenter", function () { info.textContent = label; });
    });
  }
  var yb = top + 3 * PH + 2 * GAPY;
  [1, 5, 10, 15, 20, 25, 30, 35, 40].forEach(function (i) { S("text", { x: X(i), y: yb + 16, "text-anchor": "middle", "font-size": 11, fill: "#666" }, svg, i); });
  S("text", { x: (L + W) / 2, y: yb + 34, "text-anchor": "middle", "font-size": 12 }, svg, "n (거듭제곱 횟수)");
  S("text", { x: 14, y: Hh / 2, "font-size": 12, transform: "rotate(-90 14 " + Hh / 2 + ")", "text-anchor": "middle" }, svg, "가장 가까운 정수까지의 거리");
  root.appendChild(info);
})();

// ---------- Figure 4: Salem root pairs ----------
(function () {
  var root = document.getElementById("fig-pairs-app"), B = BASES[1];
  var U = 120, W = 520, Hh = 330, cx = 190, cy = 165;
  var X = function (v) { return cx + v * U; }, Y = function (v) { return cy - v * U; };
  var svg = S("svg", { viewBox: "0 0 " + W + " " + Hh, role: "img", "aria-label": "살렘 수 x^4-x^3-x^2-x+1 의 네 근과 짝" }, root);
  S("defs", {}, svg).innerHTML = '<marker id="pa" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse"><path d="M0,0L10,5L0,10z" fill="context-stroke"/></marker>';
  S("line", { x1: X(-1.4), y1: cy, x2: X(2.6), y2: cy, stroke: "#999" }, svg); S("line", { x1: cx, y1: Y(1.3), x2: cx, y2: Y(-1.3), stroke: "#999" }, svg);
  S("circle", { cx: cx, cy: cy, r: U, fill: "none", stroke: "#666", "stroke-dasharray": "5 4", "stroke-width": 1.5 }, svg);
  var b = [B.beta, 0], ib = B.conj[0], z = B.conj[1], zb = B.conj[2];
  S("path", { d: "M" + X(ib[0]) + "," + (cy - 8) + " Q" + X((ib[0] + b[0]) / 2) + "," + (cy - 95) + " " + X(b[0]) + "," + (cy - 8), fill: "none", stroke: "#a31f1f", "stroke-width": 2.2, class: "dash-anim", "marker-start": "url(#pa)", "marker-end": "url(#pa)" }, svg);
  S("text", { x: X((ib[0] + b[0]) / 2), y: cy - 60, "text-anchor": "middle", "font-size": 14, fill: "#a31f1f" }, svg, "β ↔ 1/β");
  S("path", { d: "M" + (X(z[0]) - 8) + "," + (Y(z[1]) + 8) + " Q" + (X(z[0]) - 70) + "," + cy + " " + (X(zb[0]) - 8) + "," + (Y(zb[1]) - 8), fill: "none", stroke: "#1a3d99", "stroke-width": 2.2, class: "dash-anim", "marker-start": "url(#pa)", "marker-end": "url(#pa)" }, svg);
  S("text", { x: X(z[0]) - 60, y: cy - 6, "text-anchor": "end", "font-size": 14, fill: "#1a3d99" }, svg, "z ↔ 1/z = z̄");
  var info = H('<p class="fig-note">점에 마우스를 올리면 값이 보인다</p>');
  [[b, "pt-beta", "β", 12, 22], [ib, "pt-conj", "1/β", -10, 22], [z, "pt-conj", "z", 22, -14], [zb, "pt-conj", "z̄", 22, 26]].forEach(function (p) {
    var label = p[2] + " = " + cfmt(p[0]);
    var e = S("circle", { cx: X(p[0][0]), cy: Y(p[0][1]), r: 7, class: "pt " + p[1], tabindex: 0, "aria-label": label }, svg);
    S("title", {}, e, label);
    S("text", { x: X(p[0][0]) + p[3] - 12, y: Y(p[0][1]) + p[4], "font-size": 12 }, svg, label);
    var showv = function () { info.textContent = label + " (크기 " + fmt(Math.hypot(p[0][0], p[0][1])) + ")"; };
    e.addEventListener("mouseenter", showv); e.addEventListener("focus", showv);
  });
  var g = S("g", {}, svg);
  S("rect", { x: 300, y: 270, width: 212, height: 46, rx: 6, fill: "#fffbe6", stroke: "#c9b458" }, g);
  S("text", { x: 406, y: 290, "text-anchor": "middle", "font-size": 13 }, g, "근은 항상 α ↔ 1/α 짝");
  S("text", { x: 406, y: 308, "text-anchor": "middle", "font-size": 13 }, g, "→ 차수는 짝수");
  root.appendChild(info);
})();

// ---------- Figure 5: interactive greedy step visualizer ----------
(function () {
  var root = document.getElementById("fig-greedy-app"); if (!root) return;
  var PRESETS = [
    { name: "황금비 근사 (1.618, x=0.7)", beta: 1.618, x0: 0.7, label: "β=1.618" },
    { name: "10진법 (1/7)", beta: 10, x0: 1 / 7, label: "β=10" },
    { name: "2진법 (1/3)", beta: 2, x0: 1 / 3, label: "β=2" },
    { name: "황금비 (1/2)", beta: (1 + Math.sqrt(5)) / 2, x0: 0.5, label: "β=φ" }
  ];
  var MAX = 10, SUBS = "₀₁₂₃₄₅₆₇₈₉";
  function sub(n) { return String(n).replace(/\d/g, function (c) { return SUBS[+c]; }); }
  function clamp(v, lo, hi) { return Math.max(lo, Math.min(hi, v)); }

  var pCtl = H('<div class="fig-controls" role="group" aria-label="진법과 분수 선택">' +
    PRESETS.map(function (p, i) { return '<button type="button" id="gr-p' + i + '" data-preset="' + i + '">' + p.name + '</button>'; }).join("") +
    '</div>');
  var svgWrap = document.createElement("div");
  var note = H('<p class="fig-note" aria-live="polite"></p>');
  var ctl = H('<div class="fig-controls"><button type="button" id="gr-next">다음 자리</button><button type="button" id="gr-reset">처음부터</button></div>');
  root.append(pCtl, svgWrap, note, ctl);

  var pBtns = PRESETS.map(function (_, i) { return pCtl.querySelector("#gr-p" + i); });
  var nextBtn = ctl.querySelector("#gr-next"), resetBtn = ctl.querySelector("#gr-reset");
  var curIdx = 0, preset = PRESETS[0], xs = [], ds = [];

  function render() {
    var beta = preset.beta, k = ds.length, x = xs[k], y = beta * x, d = Math.floor(y), r = y - d;
    var W = 660, Hh = 285, L = 48, Rr = 48, YT = 104, YB = 220;
    var span = W - L - Rr, botU = span / beta, topU = Math.max(botU, 260);
    var XT = function (v) { return L + v * topU; }, XB = function (v) { return L + v * botU; };
    var svg = S("svg", { viewBox: "0 0 " + W + " " + Hh, role: "img", "aria-label": preset.name + " 베타 전개의 한 단계" });
    S("defs", {}, svg).innerHTML = '<marker id="ga" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M0,0L10,5L0,10z" fill="context-stroke"/></marker>';

    // inline equation banner
    var cmp = beta < 2 ? (d >= 1 ? ", ≥ 1" : ", < 1") : "";
    var eqText = "βx" + sub(k) + " = " + y.toFixed(4) + " = " + d + " + x" + sub(k + 1) +
      "  (d" + sub(k + 1) + " = " + d + ", x" + sub(k + 1) + " = " + r.toFixed(4) + cmp + ")";
    S("rect", { x: 16, y: 10, width: W - 32, height: 34, rx: 6, fill: "#f5f7fc", stroke: "#c8d6f0" }, svg);
    S("text", { x: W / 2, y: 27, "text-anchor": "middle", "dominant-baseline": "central", "font-size": 13.5, "font-weight": "bold", fill: "#1d1d1f" }, svg, eqText);

    // top line [0, 1)
    S("line", { x1: XT(0), x2: XT(1), y1: YT, y2: YT, stroke: "#333", "stroke-width": 2 }, svg);
    [0, 1].forEach(function (v) {
      S("line", { x1: XT(v), x2: XT(v), y1: YT - 6, y2: YT + 6, stroke: "#333" }, svg);
      S("text", { x: XT(v), y: YT + 20, "text-anchor": "middle", "font-size": 12, fill: "#444" }, svg, String(v));
    });
    S("text", { x: XT(1) + 14, y: YT + 4, "font-size": 13, fill: "#333" }, svg, "남은 부분 구간 [0, 1)");

    // bottom line [0, beta) and active digit interval highlight
    var hiEnd = Math.min(d + 1, beta);
    S("rect", {
      x: XB(d), y: YB - 11, width: Math.max(XB(hiEnd) - XB(d), 2), height: 22, rx: 3,
      fill: d > 0 ? "#fde4e4" : "#e8f0fe", stroke: d > 0 ? "#e5a3a3" : "#aac2f0", "stroke-width": 1
    }, svg);
    S("line", { x1: XB(0), x2: XB(beta), y1: YB, y2: YB, stroke: "#333", "stroke-width": 2 }, svg);
    var maxInt = Math.floor(beta), isIntBeta = Math.abs(beta - maxInt) <= 1e-6;
    for (var v = 0; v <= maxInt; v++) {
      S("line", { x1: XB(v), x2: XB(v), y1: YB - 6, y2: YB + 6, stroke: "#333" }, svg);
      var tLab = (v === maxInt && isIntBeta) ? (v + " (β)") : String(v);
      S("text", { x: XB(v), y: YB + 22, "text-anchor": "middle", "font-size": 12, fill: "#444" }, svg, tLab);
    }
    if (!isIntBeta) {
      S("line", { x1: XB(beta), x2: XB(beta), y1: YB - 6, y2: YB + 6, stroke: "#333" }, svg);
      S("text", { x: XB(beta), y: YB + 22, "text-anchor": "middle", "font-size": 12, fill: "#444" }, svg, preset.label);
    }
    if (beta <= 2.001) {
      S("text", { x: XB(0.5), y: YB - 16, "text-anchor": "middle", "font-size": 12, "font-weight": d === 0 ? "bold" : "normal", fill: d === 0 ? "#1f4fbf" : "#666" }, svg, "정수 부분 0");
      S("text", { x: XB((1 + beta) / 2), y: YB - 16, "text-anchor": "middle", "font-size": 12, "font-weight": d === 1 ? "bold" : "normal", fill: d === 1 ? "#c62828" : "#666" }, svg, "정수 부분 1");
    } else {
      S("text", { x: clamp(XB((d + hiEnd) / 2), L + 34, W - 44), y: YB - 16, "text-anchor": "middle", "font-size": 12, "font-weight": "bold", fill: d > 0 ? "#c62828" : "#1f4fbf" }, svg, "정수 부분 " + d);
    }

    // arrows: x_k --(× β)--> βx_k and βx_k --(-d)--> x_{k+1}
    var x1 = XT(x), y1 = YT + 9, x2 = XB(y), y2 = YB - 11, xr = XT(r);
    S("line", { x1: x1, y1: y1, x2: x2, y2: y2, stroke: "#1f4fbf", "stroke-width": 2, "stroke-dasharray": "5 4", "marker-end": "url(#ga)" }, svg);
    S("text", { x: clamp(x1 * 0.42 + x2 * 0.58 + (x2 >= x1 ? 16 : -16), L + 16, W - 26), y: y1 * 0.42 + y2 * 0.58, "text-anchor": "middle", "font-size": 12.5, "font-weight": "bold", fill: "#1f4fbf" }, svg, "× β");

    var cx, cy, retLab, lx, ly;
    if (d > 0) {
      cx = (x2 + xr) / 2 + (x2 >= xr ? -28 : 28);
      cy = (YT + YB) / 2 - 14;
      retLab = "−" + d;
      lx = clamp(0.25 * x2 + 0.5 * cx + 0.25 * xr + (x2 >= xr ? -16 : 16), L + 18, W - 26);
      ly = 0.25 * (YB - 9) + 0.5 * cy + 0.25 * (YT + 10) - 4;
    } else {
      var dir = x2 < W - 130 ? 1 : -1;
      cx = (x2 + xr) / 2 + dir * 42;
      cy = (YT + YB) / 2;
      retLab = "−0 (그대로)";
      lx = clamp(0.25 * x2 + 0.5 * cx + 0.25 * xr + dir * 36, L + 44, W - 54);
      ly = cy + 4;
    }
    S("path", { d: "M" + x2 + "," + (YB - 9) + " Q" + cx + "," + cy + " " + xr + "," + (YT + 10), fill: "none", stroke: "#c62828", "stroke-width": 2, "marker-end": "url(#ga)" }, svg);
    S("text", { x: lx, y: ly, "text-anchor": "middle", "font-size": d > 0 ? 13 : 12, "font-weight": "bold", fill: "#c62828" }, svg, retLab);

    // plotted points: x_k (black), x_{k+1} (red), βx_k (blue)
    S("circle", { cx: x1, cy: YT, r: 6.5, fill: "#1d1d1f" }, svg);
    S("circle", { cx: xr, cy: YT, r: 6.5, fill: "#c62828", stroke: "#fff", "stroke-width": 1.5 }, svg);
    S("circle", { cx: x2, cy: YB, r: 6.5, fill: "#1f4fbf" }, svg);

    var tx = clamp(x1, L + 42, W - 48), rx = clamp(xr, L + 42, W - 48), close = Math.abs(tx - rx) < 115;
    if (close) S("line", { x1: x1, y1: YT - 8, x2: tx, y2: YT - 24, stroke: "#999", "stroke-width": 1 }, svg);
    S("text", { x: tx, y: close ? YT - 31 : YT - 15, "text-anchor": "middle", "font-size": 12.5, "font-weight": "bold", fill: "#1d1d1f" }, svg, "x" + sub(k) + " = " + x.toFixed(4));
    S("text", { x: rx, y: YT - 15, "text-anchor": "middle", "font-size": 12.5, "font-weight": "bold", fill: "#c62828" }, svg, "x" + sub(k + 1) + " = " + r.toFixed(4));
    S("text", { x: clamp(x2, L + 48, W - 56), y: YB + 46, "text-anchor": "middle", "font-size": 12.5, "font-weight": "bold", fill: "#1f4fbf" }, svg, "βx" + sub(k) + " = " + y.toFixed(4));

    svgWrap.replaceChildren(svg);
    note.innerHTML = "단계 " + (k + 1) + " (" + preset.label + "): $x_" + k + "=" + x.toFixed(4) + "$, $\\beta x_" + k + "=" + y.toFixed(4) + "$ → 정수 부분 <b style='color:#c62828'>" + d +
      "</b>이 자리 숫자 $d_" + (k + 1) + "$, 남은 $" + r.toFixed(4) + "$이 다음 $x_" + (k + 1) + "$.<br>지금까지 숫자: <b>0." + (ds.join("") || "") + "<span style='color:#c62828'>" + d + "</span></b>";
    renderMath(note);
    nextBtn.disabled = k >= MAX - 1;
  }

  function selectPreset(idx) {
    curIdx = idx;
    preset = PRESETS[idx];
    pBtns.forEach(function (b, i) { b.setAttribute("aria-pressed", i === idx ? "true" : "false"); });
    xs = [preset.x0];
    ds = [];
    render();
  }
  function reset() { selectPreset(curIdx); }

  pBtns.forEach(function (b, i) { b.onclick = function () { selectPreset(i); }; });
  nextBtn.onclick = function () {
    if (ds.length >= MAX - 1) return;
    var x = xs[ds.length], y = preset.beta * x, d = Math.floor(y);
    ds.push(d); xs.push(y - d); render();
  };
  resetBtn.onclick = reset;
  selectPreset(0);
})();

// ---------- Figure A: place values and 0.375 ----------
(function () {
  var root = document.getElementById("fig-place-app"); if (!root) return;
  var cols = [["10^{-1}", "1/10", 3], ["10^{-2}", "1/100", 7], ["10^{-3}", "1/1000", 5]];
  var svg = S("svg", { viewBox: "0 0 520 150", role: "img", "aria-label": "0.375의 자리값" }, root);
  S("text", { x: 70, y: 80, "font-size": 30, "text-anchor": "middle" }, svg, "0");
  S("text", { x: 110, y: 80, "font-size": 30, "text-anchor": "middle" }, svg, ".");
  cols.forEach(function (c, i) {
    var x = 190 + i * 120;
    S("rect", { x: x - 40, y: 40, width: 80, height: 60, class: "box" }, svg);
    S("text", { x: x, y: 82, "font-size": 30, "text-anchor": "middle" }, svg, c[2]);
    S("text", { x: x, y: 28, "font-size": 15, "text-anchor": "middle", fill: "#1f4fbf" }, svg, c[1]);
    S("text", { x: x, y: 128, "font-size": 15, "text-anchor": "middle" }, svg, c[2] + " × " + c[1]);
  });
  root.appendChild(H('<p class="fig-note">$0.375=\\frac{3}{10}+\\frac{7}{100}+\\frac{5}{1000}$</p>'));
  renderMath(root);
})();

// ---------- Figure B: size (modulus) and the unit circle ----------
(function () {
  var root = document.getElementById("fig-quarter-app"); if (!root) return;
  var U = 68, cx = 70, cy = 180, svg = S("svg", { viewBox: "0 0 260 290", role: "img", "aria-label": "크기 0.5, 1, 2인 복소수와 크기 1인 점들의 원" }, root);
  var X = function (v) { return cx + v * U; }, Y = function (v) { return cy - v * U; };
  S("line", { x1: X(-0.9), y1: cy, x2: 252, y2: cy, stroke: "#999" }, svg); S("line", { x1: cx, y1: Y(-0.7), x2: cx, y2: 8, stroke: "#999" }, svg);
  S("text", { x: 238, y: cy + 28, "font-size": 12, fill: "#666" }, svg, "Re"); S("text", { x: cx + 6, y: 16, "font-size": 12, fill: "#666" }, svg, "Im");
  [1, 2].forEach(function (t) {
    S("line", { x1: X(t), y1: cy - 3, x2: X(t), y2: cy + 3, stroke: "#666" }, svg); S("text", { x: X(t), y: cy + 15, "font-size": 11, fill: "#666", "text-anchor": "middle" }, svg, t);
    S("line", { x1: cx - 3, y1: Y(t), x2: cx + 3, y2: Y(t), stroke: "#666" }, svg); S("text", { x: cx - 7, y: Y(t) + 4, "font-size": 11, fill: "#666", "text-anchor": "end" }, svg, t);
  });
  S("circle", { cx: cx, cy: cy, r: U, fill: "none", stroke: "#1f4fbf", "stroke-width": 1.5, "stroke-dasharray": "5 4" }, svg);
  [[0.3, 0.4, "크기 0.5"], [0.6, 0.8, "크기 1"], [1.2, 1.6, "크기 2"]].forEach(function (p) {
    S("line", { x1: cx, y1: cy, x2: X(p[0]), y2: Y(p[1]), stroke: "#555" }, svg);
    var c = S("circle", { cx: X(p[0]), cy: Y(p[1]), r: 5, class: p[2] === "크기 1" ? "pt-beta" : "pt-conj" }, svg);
    S("title", {}, c, p[0] + " + " + p[1] + "i, " + p[2]);
    S("text", { x: X(p[0]) + 9, y: Y(p[1]) + 4, "font-size": 12 }, svg, p[2]);
  });
  S("text", { x: 8, y: 273, "font-size": 11, fill: "#444" }, svg, "크기 = 원점까지의 거리");
  S("text", { x: 8, y: 287, "font-size": 11, fill: "#444" }, svg, "크기 1인 점은 모두 이 원 위");
})();

// light amber/peach -> orange-red -> crimson -> deep burgundy, t in [0,1]
function stepColor(t) {
  var st = [[253, 212, 158], [239, 101, 72], [179, 0, 0], [92, 0, 56]], f = Math.min(Math.max(t, 0), 1) * 3, i = Math.min(Math.floor(f), 2), u = f - i;
  return "rgb(" + [0, 1, 2].map(function (k) { return Math.round(st[i][k] + (st[i + 1][k] - st[i][k]) * u); }).join(",") + ")";
}

// ---------- Figure C: golden ratio, 1/7: every possible remainder (grey) and the ones really reached (colour) ----------
(function () {
  var root = document.getElementById("fig-box-app"); if (!root || typeof BetaEngine === "undefined") return;
  var phi = (1 + Math.sqrt(5)) / 2, phiC = (1 - Math.sqrt(5)) / 2, den = 7, bound = 1 / (1 - Math.abs(phiC));
  var res; try { res = BetaEngine.expand({ coeffs: [1, -1, -1], num: 1, den: den, maxSteps: 100000, digitsShown: 0, walkPoints: 0, statesShown: 60 }); } catch (e) { return; }
  var W = 400, Hh = 340, L = 60, T = 24, PW = 300, PH = 280, ymax = 2.9;
  var X = function (v) { return L + v * PW; }, Y = function (v) { return T + PH / 2 - v * PH / 2 / ymax; };
  var svg = S("svg", { viewBox: "0 0 " + W + " " + Hh, role: "img", "aria-label": "황금비, 1/7: 가능한 나머지(회색)와 실제로 나온 나머지(색)" }, root);
  S("defs", {}, svg).innerHTML = '<marker id="bx-ahr" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,0L10,5L0,10z" fill="#c62828"/></marker>';
  S("rect", { x: X(0), y: Y(bound), width: PW, height: Y(-bound) - Y(bound), fill: "#fafafa", stroke: "#333", "stroke-width": 1.5 }, svg);
  S("line", { x1: X(0), y1: Y(0), x2: X(1), y2: Y(0), stroke: "#ccc" }, svg);
  [0, 0.5, 1].forEach(function (v) { S("text", { x: X(v), y: Y(-bound) + 15, "font-size": 11, fill: "#666", "text-anchor": "middle" }, svg, v); });
  [-2, 0, 2].forEach(function (v) { S("text", { x: X(0) - 6, y: Y(v) + 4, "font-size": 11, fill: "#666", "text-anchor": "end" }, svg, v); });
  S("text", { x: X(0.5), y: Hh - 6, "font-size": 12, "text-anchor": "middle" }, svg, "진짜 값 x");
  S("text", { x: 12, y: Y(0), "font-size": 12, "text-anchor": "middle", transform: "rotate(-90 12 " + Y(0) + ")" }, svg, "켤레 쪽 값 x′");
  var j, i;
  for (i = -40; i <= 40; i++) for (j = -40; j <= 40; j++) { // all (c0,c1) with 0 <= x < 1 and |x'| <= bound
    var x = (i + j * phi) / den, xc = (i + j * phiC) / den;
    if (x >= 0 && x < 1 && Math.abs(xc) < bound) {
      var g = S("circle", { cx: X(x), cy: Y(xc), r: 2, fill: "#aaa" }, svg);
      S("title", {}, g, "(c0,c1) = (" + i + "," + j + ")");
    }
  }
  var seen = {}, vis = [], steps = [], repeatStep = null;
  for (i = 0; i < res.states.length; i++) {
    var s = res.states[i], key = s.c.join(",");
    var c0 = +s.c[0], c1 = +s.c[1];
    var pt = { k: s.k, c0: c0, c1: c1, x: (c0 + c1 * phi) / den, xc: (c0 + c1 * phiC) / den, repeatOf: null };
    if (seen[key] != null) {
      pt.repeatOf = seen[key];
      repeatStep = pt;
      steps.push(pt);
      break;
    }
    seen[key] = vis.length;
    vis.push(pt);
    steps.push(pt);
  }
  var dynG = S("g", {}, svg);
  var grad = "linear-gradient(90deg," + stepColor(0) + "," + stepColor(0.33) + "," + stepColor(0.66) + "," + stepColor(1) + ")";
  var leg = H('<p class="fig-legend"><span><i style="width:8px;height:8px;border-radius:50%;background:#aaa"></i>가능한 값</span>' +
    '<span><i class="lg-grad" style="background:' + grad + '"></i>실제로 나온 값 (처음 → 마지막)</span></p>');
  var note = H('<p class="fig-note" aria-live="polite"></p>');
  var maxIdx = Math.max(steps.length - 1, 0);
  var ctl = H('<div class="fig-controls">' +
    '<button type="button" id="bx-reset">처음부터</button>' +
    '<button type="button" id="bx-prev">이전</button>' +
    '<button type="button" id="bx-next">다음 단계</button>' +
    '<button type="button" id="bx-play">자동 재생</button>' +
    '<label for="bx-slider">단계 k = <output id="bx-out">' + maxIdx + '</output> ' +
    '<input type="range" id="bx-slider" min="0" max="' + maxIdx + '" value="' + maxIdx + '" aria-label="단계 k"></label></div>');
  root.append(leg, note, ctl);

  var prevBtn = ctl.querySelector("#bx-prev"), nextBtn = ctl.querySelector("#bx-next");
  var playBtn = ctl.querySelector("#bx-play"), resetBtn = ctl.querySelector("#bx-reset");
  var slider = ctl.querySelector("#bx-slider"), out = ctl.querySelector("#bx-out");
  slider.setAttribute("min", 0);
  slider.setAttribute("max", maxIdx);
  var shown = steps.length, stepping = false, timer = null;

  function stop() { clearInterval(timer); timer = null; playBtn.textContent = "자동 재생"; }
  function render() {
    var nodes = [];
    var idx = Math.max(shown - 1, 0), cur = steps[idx];
    var isRepeat = stepping && cur && cur.repeatOf != null;
    var visShown = Math.min(shown, vis.length);
    if (stepping && visShown > 1) {
      var poly = S("polyline", {
        points: vis.slice(0, visShown).map(function (pt) { return X(pt.x) + "," + Y(pt.xc); }).join(" "),
        fill: "none", stroke: "rgba(0,0,0,0.22)", "stroke-width": 1.3
      });
      nodes.push(poly);
    }
    for (var n = 0; n < visShown; n++) {
      var vpt = vis[n], isCur = stepping && !isRepeat && n === idx;
      var col = stepColor(vis.length > 1 ? n / (vis.length - 1) : 0);
      var p = S("circle", {
        cx: X(vpt.x), cy: Y(vpt.xc), r: isCur ? 7.5 : 5.5, fill: col,
        stroke: isCur ? "#1d1d1f" : "#222", "stroke-width": isCur ? 2.4 : 0.7
      });
      S("title", {}, p, "(c0,c1) = (" + vpt.c0 + "," + vpt.c1 + "), 단계 " + vpt.k);
      nodes.push(p);
      if (isCur) {
        var cx = X(vpt.x), cy = Y(vpt.xc), pw = 38, ph = 18;
        var px = Math.max(L + 4, Math.min(W - pw - 4, cx < 310 ? cx + 11 : cx - 11 - pw));
        var py = Math.max(T + 4, Math.min(T + PH - ph - 4, cy - ph / 2));
        nodes.push(S("rect", { x: px, y: py, width: pw, height: ph, rx: 4, fill: "#fff", stroke: "#1d1d1f", "stroke-width": 1.2 }));
        nodes.push(S("text", { x: px + pw / 2, y: py + ph / 2, "text-anchor": "middle", "dominant-baseline": "central", "font-size": 11, "font-weight": "bold", fill: "#1d1d1f" }, null, "k=" + vpt.k));
      }
    }
    if (isRepeat && idx > 0) {
      var prev = steps[idx - 1];
      var x1 = X(prev.x), y1 = Y(prev.xc), x2 = X(cur.x), y2 = Y(cur.xc);
      var dx = x2 - x1, dy = y2 - y1, dist = Math.hypot(dx, dy) || 1;
      var bend = Math.max(16, Math.min(34, dist * 0.45));
      var mx = (x1 + x2) / 2 - (dy / dist) * bend, my = (y1 + y2) / 2 + (dx / dist) * bend;
      var tdx = x2 - mx, tdy = y2 - my, tdist = Math.hypot(tdx, tdy) || 1;
      var ex = x2 - (tdx / tdist) * 9, ey = y2 - (tdy / tdist) * 9;
      nodes.push(S("path", {
        d: "M" + x1 + "," + y1 + " Q" + mx + "," + my + " " + ex + "," + ey,
        fill: "none", stroke: "#c62828", "stroke-width": 2.2, "stroke-dasharray": "5 3", "marker-end": "url(#bx-ahr)"
      }));
      var repCol = stepColor(vis.length > 1 ? cur.repeatOf / (vis.length - 1) : 0);
      var rp = S("circle", { cx: x2, cy: y2, r: 7.5, fill: repCol, stroke: "#c62828", "stroke-width": 2.6 });
      S("title", {}, rp, "(c0,c1) = (" + cur.c0 + "," + cur.c1 + "), 단계 " + cur.k + " (=단계 " + cur.repeatOf + ")");
      nodes.push(rp);
      var rpw = 76, rph = 18;
      var rpx = Math.max(L + 4, Math.min(W - rpw - 4, x2 < 300 ? x2 + 11 : x2 - 11 - rpw));
      var rpy = Math.max(T + 4, Math.min(T + PH - rph - 4, y2 - rph / 2));
      nodes.push(S("rect", { x: rpx, y: rpy, width: rpw, height: rph, rx: 4, fill: "#fff", stroke: "#c62828", "stroke-width": 1.4 }));
      nodes.push(S("text", { x: rpx + rpw / 2, y: rpy + rph / 2, "text-anchor": "middle", "dominant-baseline": "central", "font-size": 11, "font-weight": "bold", fill: "#c62828" }, null, "k=" + cur.k + " (=k=" + cur.repeatOf + ")"));
    }
    dynG.replaceChildren.apply(dynG, nodes);
    slider.value = idx;
    out.textContent = cur ? cur.k : 0;
    prevBtn.disabled = shown <= 1;
    nextBtn.disabled = shown >= steps.length;
    if (stepping && cur) {
      if (isRepeat) {
        note.textContent = "단계 " + cur.k + ": (c₀, c₁) = (" + cur.c0 + ", " + cur.c1 + "), x = " + fmt(cur.x) + ", x′ = " + fmt(cur.xc) + " — 단계 " + cur.repeatOf + "과 같은 값으로 돌아옴! (여기서부터 반복)";
      } else {
        note.textContent = "단계 " + cur.k + ": (c₀, c₁) = (" + cur.c0 + ", " + cur.c1 + "), x = " + fmt(cur.x) + ", x′ = " + fmt(cur.xc) + " (현재까지 " + visShown + "/" + vis.length + "개 방문)";
      }
    } else if (repeatStep) {
      note.textContent = "나온 서로 다른 값 " + vis.length + "개 (단계 " + repeatStep.k + "에서 단계 " + repeatStep.repeatOf + "으로 돌아와 반복). 가로·세로 눈금 간격은 다르다.";
    } else {
      note.textContent = "나온 서로 다른 값 " + vis.length + "개. 가로·세로 눈금 간격은 다르다.";
    }
  }
  function stepNext() {
    stepping = true;
    if (shown < steps.length) { shown++; render(); }
    if (shown >= steps.length) stop();
  }
  resetBtn.onclick = function () { stop(); stepping = true; shown = 1; render(); };
  prevBtn.onclick = function () { stop(); stepping = true; if (shown > 1) shown--; render(); };
  nextBtn.onclick = function () { stop(); stepNext(); };
  playBtn.onclick = function () {
    if (timer) return stop();
    stepping = true;
    if (shown >= steps.length) { shown = 1; render(); }
    playBtn.textContent = "멈춤";
    timer = setInterval(stepNext, 600);
  };
  slider.addEventListener("input", function () { stop(); stepping = true; shown = +slider.value + 1; render(); });
  finishers.push(function () { stop(); stepping = false; shown = steps.length; render(); });
  render();
})();

// ---------- Figure D: Pisot box vs Salem walk (engine walk, conjugate side, 1/7) ----------
(function () {
  var root = document.getElementById("fig-salemwalk-app"); if (!root || typeof BetaEngine === "undefined") return;
  var cases = [["피조 수: 황금비", [1, -1, -1]], ["살렘 수", [1, -1, -1, -1, 1]]], N = 200, LINES = 30, SZ = 260;
  var row = H('<div style="display:flex;flex-wrap:wrap;justify-content:center;gap:1rem"></div>'); root.appendChild(row);
  var panels = [];
  cases.forEach(function (cs) {
    var res; try { res = BetaEngine.expand({ coeffs: cs[1], num: 1, den: 7, maxSteps: 200000, digitsShown: 0, walkPoints: N }); } catch (e) { return; }
    var pts = (res.walk || []).slice(0, N);
    if (res.found && pts.length) while (pts.length < N) pts.push(pts[pts.length - res.period]); // the run stopped at the first repeat; the orbit continues the cycle exactly
    var cell = H('<div style="text-align:center"><div style="font-weight:bold">' + cs[0] + '</div></div>');
    var cv = document.createElement("canvas"); cv.width = cv.height = SZ; cv.setAttribute("aria-label", cs[0] + " 걸음");
    cv.style.cssText = "border:1px solid #d8d8de;background:#fff"; cell.appendChild(cv); row.appendChild(cell);
    cell.appendChild(H('<div class="fig-note">' + (res.found ? "반복 길이 " + res.period : "한도 안에 반복 없음") + '</div>'));
    var ctx = cv.getContext("2d"), R = 0, half = SZ / 2;
    pts.forEach(function (q) { R = Math.max(R, Math.abs(q[0]), Math.abs(q[1])); }); R = (R || 1) * 1.1;
    var px = function (q) { return [half + q[0] / R * (half - 10), half - q[1] / R * (half - 10)]; };
    panels.push({ pts: pts, ctx: ctx, px: px, half: half });
  });
  var grad = "linear-gradient(90deg," + stepColor(0) + "," + stepColor(0.33) + "," + stepColor(0.66) + "," + stepColor(1) + ")";
  var leg = H('<p class="fig-legend"><span><i class="lg-grad" style="background:' + grad + '"></i>처음 → 마지막 (' + N + '단계)</span>' +
    '<span><i class="lg-line" style="border-color:rgba(0,0,0,0.35)"></i>처음 ' + LINES + '단계의 이동</span></p>');
  var note = H('<p class="fig-note" aria-live="polite"></p>');
  var ctl = H('<div class="fig-controls">' +
    '<button type="button" id="sw-reset">처음부터</button>' +
    '<button type="button" id="sw-next">다음 단계</button>' +
    '<button type="button" id="sw-play">자동 재생</button>' +
    '<label for="sw-slider">표시 점 수 <output id="sw-out">' + N + '</output> / ' + N + ' ' +
    '<input type="range" id="sw-slider" min="1" max="' + N + '" value="' + N + '" aria-label="표시할 점 수"></label></div>');
  root.append(leg, note, ctl);

  var resetBtn = ctl.querySelector("#sw-reset"), nextBtn = ctl.querySelector("#sw-next");
  var playBtn = ctl.querySelector("#sw-play"), slider = ctl.querySelector("#sw-slider"), out = ctl.querySelector("#sw-out");
  var count = N, timer = null;

  function stop() { clearInterval(timer); timer = null; playBtn.textContent = "자동 재생"; }
  function drawPanel(panel) {
    var ctx = panel.ctx, pts = panel.pts, px = panel.px, half = panel.half;
    var lim = Math.min(count, pts.length);
    ctx.clearRect(0, 0, SZ, SZ);
    ctx.strokeStyle = "#ddd"; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(0, half); ctx.lineTo(SZ, half); ctx.moveTo(half, 0); ctx.lineTo(half, SZ); ctx.stroke();
    var lineLim = Math.min(lim, LINES);
    if (lineLim > 1) {
      ctx.strokeStyle = "rgba(0,0,0,0.18)"; ctx.lineWidth = 1;
      ctx.beginPath();
      for (var j = 0; j < lineLim; j++) {
        var lp = px(pts[j]);
        if (j) ctx.lineTo(lp[0], lp[1]); else ctx.moveTo(lp[0], lp[1]);
      }
      ctx.stroke();
    }
    var denom = Math.max(pts.length - 1, 1);
    for (var i = 0; i < lim; i++) {
      var p = px(pts[i]);
      ctx.fillStyle = stepColor(i / denom);
      ctx.beginPath(); ctx.arc(p[0], p[1], 2.5, 0, 6.2832); ctx.fill();
    }
    if (lim > 0) {
      var last = px(pts[lim - 1]);
      ctx.fillStyle = stepColor((lim - 1) / denom);
      ctx.beginPath(); ctx.arc(last[0], last[1], 4.2, 0, 6.2832); ctx.fill();
      ctx.strokeStyle = "#fff"; ctx.lineWidth = 2.6;
      ctx.beginPath(); ctx.arc(last[0], last[1], 5.4, 0, 6.2832); ctx.stroke();
      ctx.strokeStyle = "#1d1d1f"; ctx.lineWidth = 1.6;
      ctx.beginPath(); ctx.arc(last[0], last[1], 5.4, 0, 6.2832); ctx.stroke();
    }
  }
  function render() {
    panels.forEach(drawPanel);
    slider.value = count;
    out.textContent = count;
    nextBtn.disabled = count >= N;
    note.textContent = "단계 0 ~ " + (count - 1) + " (" + count + "/" + N + "개 점)";
  }
  function stepNext() {
    if (count < N) { count++; render(); }
    if (count >= N) stop();
  }
  resetBtn.onclick = function () { stop(); count = 1; render(); };
  nextBtn.onclick = function () { stop(); stepNext(); };
  playBtn.onclick = function () {
    if (timer) return stop();
    if (count >= N) { count = 1; render(); }
    playBtn.textContent = "멈춤";
    timer = setInterval(stepNext, 60);
  };
  slider.addEventListener("input", function () { stop(); count = +slider.value; render(); });
  finishers.push(function () { stop(); count = N; render(); });
  render();
})();
