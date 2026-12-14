// Results figures (rho, map, share, length, unres). Static inline SVG, data from RESULTS (data.js).
(function () {
  "use strict";
  var NS = "http://www.w3.org/2000/svg";
  function S(tag, attrs, parent, text) {
    var e = document.createElementNS(NS, tag);
    for (var k in attrs) e.setAttribute(k, attrs[k]);
    if (text != null) e.textContent = text;
    if (parent) parent.appendChild(e);
    return e;
  }
  function tip(el, text) { S("title", {}, el, text); el.setAttribute("data-tip", text); return el; }
  var numberFormat = new Intl.NumberFormat("en-US", { maximumFractionDigits: 1 });
  function comma(n) { return numberFormat.format(n); }
  function pct(x) { return (Math.round(x * 1000) / 10).toFixed(1) + "%"; }
  // returns {svg, note}; note shows the hovered/tapped item text (hover is not available on touch screens)
  function frame(id, w, h, label, hint) {
    var root = document.getElementById(id + "-app");
    if (!root) return null;
    var svg = S("svg", { viewBox: "0 0 " + w + " " + h, role: "img", "aria-label": label, "font-family": "inherit" });
    var note = document.createElement("p");
    note.className = "fig-note"; note.setAttribute("aria-live", "polite"); note.textContent = hint;
    root.append(svg, note);
    function show(e) { var t = e.target.closest ? e.target.closest("[data-tip]") : null; if (t) note.textContent = t.getAttribute("data-tip"); }
    svg.addEventListener("mouseover", show); svg.addEventListener("click", show);
    return { svg: svg, note: note, root: root };
  }
  var INK = "#1d1d1f", GRID = "#d8d8de", MUTED = "#555";

  // ---------- rho: tail + loop ----------
  var SUBS = "₀₁₂₃₄₅₆₇₈₉";
  function sub(n) { return String(n).replace(/\d/g, function (c) { return SUBS[+c]; }); }
  function rho() {
    var f = frame(
      "fig-rho", 360, 370,
      "p=2, a=8인 두 4차 살렘 수의 남은 부분 흐름 그림. 예 1(b=−17)은 순환 전 1단계 뒤 12단계 고리를 돈다. 예 2(b=0)는 순환 전 7단계 뒤 4단계 고리를 돈다.",
      "점에 마우스를 올리거나 누르면 그 단계의 정수 묶음 (c₀, c₁, c₂, c₃)과 값 xₖ가 보인다."
    );
    if (!f) return;
    var svg = f.svg;
    S("defs", {}, svg).innerHTML = '<marker id="rf-arr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,0L10,5L0,10z" fill="#333"/></marker>';
    function link(a, b, r) { // arrow from dot a to dot b, trimmed by dot radius
      var dx = b[0] - a[0], dy = b[1] - a[1], d = Math.sqrt(dx * dx + dy * dy), u = r + 2;
      S("line", { x1: a[0] + dx / d * u, y1: a[1] + dy / d * u, x2: b[0] - dx / d * (u + 1), y2: b[1] - dy / d * (u + 1), stroke: "#333", "stroke-width": 1.6, "marker-end": "url(#rf-arr)" }, svg);
    }
    function ex(y0, title, coeffs, tail, n, R, dotR, tailStep, cx) {
      S("text", { x: 8, y: y0, "font-size": 13, "font-weight": "bold", fill: INK }, svg, title);
      var res = null;
      if (typeof BetaEngine !== "undefined") {
        try {
          res = BetaEngine.expand({ coeffs: coeffs, num: 1, den: 2, maxSteps: 1000, digitsShown: 0, walkPoints: 0, statesShown: tail + n + 2 });
        } catch (e) { res = null; }
      }
      function stateTip(step, kind) {
        var s = res && res.states && res.states[step];
        if (s && s.c) {
          var b = res.beta;
          var xk = (+s.c[0] + +s.c[1] * b + +s.c[2] * b * b + +s.c[3] * b * b * b) / 2;
          var base = "단계 " + step + " (" + kind + "): 정수 묶음 (" + s.c.join(", ") + "), x" + sub(step) + " ≈ " + xk.toFixed(4) + ", 다음 숫자 " + s.digit;
          return kind === "반복 시작" ? base + " — 단계 " + (tail + n) + "에서 이 묶음으로 돌아와 반복" : base;
        }
        if (kind === "순환 전") return "단계 " + step + " (순환 전: 한 번만 지나감)";
        if (kind === "반복 시작") return "단계 " + step + " (반복 시작: 단계 " + (tail + n) + "에서 이 자리로 돌아와 반복)";
        return "단계 " + step + " (반복: 고리 안, 계속 돈다)";
      }
      var cy = y0 + 22 + R + dotR, lx = cx - R, tp = [], lp = [], i;
      for (i = 0; i < tail; i++) tp.push([lx - (tail - i) * tailStep, cy]);
      for (i = 0; i < n; i++) { var th = Math.PI + i * 2 * Math.PI / n; lp.push([cx + R * Math.cos(th), cy + R * Math.sin(th)]); }
      var all = tp.concat([lp[0]]);
      for (i = 0; i < all.length - 1; i++) link(all[i], all[i + 1], dotR);
      for (i = 0; i < n; i++) link(lp[i], lp[(i + 1) % n], dotR);
      tp.forEach(function (p, j) {
        tip(S("circle", { cx: p[0], cy: p[1], r: dotR, fill: "#fff", stroke: "#555", "stroke-width": 2.2 }, svg), stateTip(j, "순환 전"));
      });
      lp.forEach(function (p, j) {
        tip(S("circle", { cx: p[0], cy: p[1], r: dotR, fill: "#c62828", stroke: "#fff", "stroke-width": 1.5 }, svg), stateTip(tail + j, j === 0 ? "반복 시작" : "반복 고리"));
      });
      var tx = (tp[0][0] + tp[tail - 1][0]) / 2, by = cy + dotR + 16;
      S("line", { x1: tp[0][0] - dotR, y1: by - 10, x2: tp[tail - 1][0] + dotR, y2: by - 10, stroke: "#555", "stroke-width": 1.5 }, svg);
      S("text", { x: tx, y: by + 8, "text-anchor": "middle", "font-size": 15, fill: INK }, svg, "순환 전 " + tail);
      S("text", { x: cx, y: cy + 5, "text-anchor": "middle", "font-size": 16, "font-weight": "bold", fill: "#c62828" }, svg, "반복 " + n);
      return cy;
    }
    ex(20, "예 1. p = 2, a = 8, b = −17 (순환 전 1, 반복 12)", [1, -8, -17, -8, 1], 1, 12, 70, 9, 70, 215);
    ex(225, "예 2. p = 2, a = 8, b = 0 (순환 전 7, 반복 4)", [1, -8, 0, -8, 1], 7, 4, 42, 8, 32, 300);
  }

  // ---------- map: (a,b) plane for p = 2 ----------
  function map(D) {
    var M = D.p2Map, W = 420, Hh = 400, ml = 58, mr = 84, mt = 12, mb = 44, A0 = 3, A1 = 120, B0 = -242, B1 = 238;
    var f = frame("fig-map", ml + W + mr, mt + Hh + mb, "p=2일 때 (a, b) 평면. 회색 띠가 계산한 범위이고 빨간 큰 점이 순환 전 길이가 2 이상인 쌍이다. 빨간 점은 주로 b=0과 b=a−1 등 a−b가 홀수인 직선 위에 모여 있고, b=−a 위에는 없다.", "빨간 점에 마우스를 올리거나 누르면 (a, b) 값이 보인다.");
    if (!f) return;
    var svg = f.svg, cw = W / (A1 - A0 + 1), sy = Hh / (B1 - B0 + 1);
    function X(a) { return ml + (a - A0) * cw; }
    function Y(b) { return mt + (B1 - b) * sy; } // top edge of cell b
    var i;
    S("rect", { x: ml, y: mt, width: W, height: Hh, fill: "#fff", stroke: "#999" }, svg);
    M.validRanges.forEach(function (r) {
      S("rect", { x: X(r[0]), y: Y(r[2]), width: cw, height: (r[2] - r[1] + 1) * sy, fill: "#d9d9de" }, svg);
    });
    [3, 30, 60, 90, 120].forEach(function (a) {
      S("text", { x: X(a) + cw / 2, y: mt + Hh + 20, "text-anchor": "middle", "font-size": 16, fill: MUTED }, svg, a);
    });
    [-240, -120, 0, 120, 240].forEach(function (b) {
      S("line", { x1: ml - 4, x2: ml, y1: Y(b) + sy / 2, y2: Y(b) + sy / 2, stroke: "#999" }, svg);
      S("text", { x: ml - 7, y: Y(b) + sy / 2 + 5, "text-anchor": "end", "font-size": 16, fill: MUTED }, svg, b);
    });
    S("text", { x: ml + W / 2, y: mt + Hh + 40, "text-anchor": "middle", "font-size": 17, "font-weight": "bold", fill: INK }, svg, "a");
    S("text", { x: 12, y: mt + 14, "font-size": 17, "font-weight": "bold", fill: INK }, svg, "b");
    var lines = [["b = 0", function (a) { return 0; }, "#1f4fbf", "7 4", 0], ["b = a−1", function (a) { return a - 1; }, "#0b6e4f", "2 3", 0], ["b = −a", function (a) { return -a; }, "#7b3fa0", "10 3 2 3", 0]];
    lines.forEach(function (L) {
      S("line", { x1: X(A0) + cw / 2, y1: Y(L[1](A0)) + sy / 2, x2: X(A1) + cw / 2, y2: Y(L[1](A1)) + sy / 2, stroke: L[2], "stroke-width": 2, "stroke-dasharray": L[3] }, svg);
      S("text", { x: ml + W + 6, y: Y(L[1](A1)) + sy / 2 + 5, "font-size": 16, "font-weight": "bold", fill: L[2] }, svg, L[0]);
    });
    M.exceptions.forEach(function (e) {
      tip(S("circle", { cx: X(e[0]) + cw / 2, cy: Y(e[1]) + sy / 2, r: 2.6, fill: "#c62828", "fill-opacity": .85 }, svg), "a=" + e[0] + ", b=" + e[1] + " (순환 전 길이 2 이상)");
    });
    var lg = document.createElement("p");
    lg.className = "fig-legend";
    lg.innerHTML = '<span><i class="lg-band"></i>계산한 범위</span><span><i class="lg-dot"></i>순환 전 길이 2 이상 (' + M.exceptions.length + '쌍)</span>' +
      '<span><i class="lg-line" style="border-color:#1f4fbf;border-top-style:dashed"></i>b=0</span><span><i class="lg-line" style="border-color:#0b6e4f;border-top-style:dotted"></i>b=a−1</span><span><i class="lg-line" style="border-color:#7b3fa0;border-top-style:dashed"></i>b=−a</span>';
    f.root.insertBefore(lg, f.note);
  }

  // ---------- horizontal bar charts ----------
  // cfg: id,label,hint,items[{name,v,tip,text,extra}],scale(v)->0..1,ticks[[v,label]],color,note
  function bars(cfg) {
    var rowH = 21, ml = 44, pw = cfg.pw || 250, mr = cfg.mr || 76, mt = 8, mb = 30, n = cfg.items.length;
    var f = frame(cfg.id, ml + pw + mr, mt + n * rowH + mb, cfg.label, cfg.hint);
    if (!f) return;
    var svg = f.svg;
    cfg.ticks.forEach(function (t) {
      var x = ml + cfg.scale(t[0]) * pw;
      S("line", { x1: x, x2: x, y1: mt, y2: mt + n * rowH, stroke: GRID }, svg);
      S("text", { x: x, y: mt + n * rowH + 18, "text-anchor": "middle", "font-size": 14, fill: MUTED }, svg, t[1]);
    });
    S("line", { x1: ml, x2: ml, y1: mt, y2: mt + n * rowH, stroke: "#777" }, svg);
    cfg.items.forEach(function (it, i) {
      var y = mt + i * rowH, g = S("g", {}, svg);
      tip(g, it.tip);
      S("rect", { x: 0, y: y, width: ml + pw + mr, height: rowH, fill: "#fff", "fill-opacity": 0 }, g); // hover target
      S("text", { x: ml - 6, y: y + rowH / 2 + 5, "text-anchor": "end", "font-size": 14, fill: INK }, g, it.name);
      var w = it.v > 0 ? Math.max(2, cfg.scale(it.v) * pw) : 0;
      if (w) S("rect", { x: ml, y: y + 3, width: w, height: rowH - 6, fill: cfg.color }, g);
      if (it.dot != null) S("circle", { cx: ml + cfg.scale(it.dot) * pw, cy: y + rowH / 2, r: 4.5, fill: "#fff", stroke: INK, "stroke-width": 2 }, g);
      S("text", { x: cfg.valueAt === "end" ? ml + pw + mr - 2 : ml + w + 5, y: y + rowH / 2 + 5, "text-anchor": cfg.valueAt === "end" ? "end" : "start", "font-size": 14, "font-weight": it.bold ? "bold" : "normal", fill: INK }, g, it.text);
      if (it.extra) S("text", { x: ml + 6, y: y + rowH / 2 + 5, "font-size": 13, fill: INK }, g, it.extra);
    });
    return f;
  }

  function share(D) {
    var ps = Object.keys(D.perPrime).map(Number);
    bars({
      id: "fig-share", pw: 240, mr: 56, color: "#1f4fbf",
      label: "소수 p별로 순환 전 길이가 1인 쌍의 비율 막대 그림. p=2에서 90%이고 p가 커질수록 줄어 p=47 이상에서는 0%이다.",
      hint: "막대의 숫자는 정수 퍼센트로 반올림했다. 막대에 마우스를 올리거나 누르면 쌍의 수와 소수 첫째 자리까지의 비율이 보인다.",
      scale: function (v) { return v / 100; }, ticks: [[0, "0"], [25, "25"], [50, "50"], [75, "75"], [100, "100%"]],
      items: ps.map(function (p) {
        var s = D.perPrime[p].sharePre1 * 100, d = D.perPrime[p];
        return { name: "p=" + p, v: s, text: Math.round(s) + "%", bold: p === 2 || p === 47, extra: "",
          tip: "p=" + p + ": 순환 전 길이 1인 쌍 " + comma(d.nPre1) + " / " + comma(d.resolved) + " (확정된 쌍 기준, " + pct(d.sharePre1) + ")" };
      })
    });
  }

  function length(D) {
    var ps = Object.keys(D.lengthVsP).map(Number), mx = 0;
    ps.forEach(function (p) { mx = Math.max(mx, D.lengthVsP[p].max); });
    var hi = Math.pow(10, Math.ceil(Math.log10(mx))), lo = 10, span = Math.log10(hi / lo);
    function lab(v) { return v >= 1e8 ? v / 1e8 + "억" : v >= 1e4 ? v / 1e4 + "만" : String(v); }
    var ticks = []; for (var v = 100; v <= hi; v *= 100) ticks.push([v, lab(v)]);
    var f = bars({
      id: "fig-length", pw: 220, mr: 80, color: "#00695c", valueAt: "end",
      label: "순환이 확정된 쌍에서 소수 p별로 순환 전 길이와 반복 길이의 합의 최댓값(막대, 로그 눈금)과 중앙값(흰 점). p가 커질수록 대체로 길어지며 최댓값은 수백만에 이른다.",
      hint: "막대에 마우스를 올리거나 누르면 정확한 값이 보인다.",
      scale: function (v) { return Math.max(0, Math.log10(v / lo)) / span; }, ticks: ticks,
      items: ps.map(function (p) {
        var d = D.lengthVsP[p];
        return { name: "p=" + p, v: d.max, dot: d.median, text: comma(d.max),
          tip: "p=" + p + ": 최댓값 " + comma(d.max) + ", 중앙값 " + comma(d.median) };
      })
    });
    if (f) f.note.insertAdjacentHTML("beforebegin", '<p class="fig-legend"><span><i class="lg-bar" style="background:#00695c"></i>최댓값</span><span><i class="lg-dot2"></i>중앙값</span><span>눈금: 로그(한 칸마다 100배)</span></p>');
  }

  function unres(D) {
    var ps = Object.keys(D.unresolvedByPrime).map(Number), tot = D.perPrime[2].rows;
    bars({
      id: "fig-unres", pw: 240, mr: 50, color: "#b35c00",
      label: "소수 p별 미결 쌍의 개수 막대 그림. p=2, 3, 5는 0개이고 p=97에서 90개로 가장 많다. 각 소수마다 " + tot + "쌍을 계산했다.",
      hint: "각 소수마다 " + comma(tot) + "쌍 중 미결 쌍의 수. 막대에 마우스를 올리거나 누르면 값이 보인다.",
      scale: function (v) { return v / 100; }, ticks: [[0, "0"], [25, "25"], [50, "50"], [75, "75"], [100, "100"]],
      items: ps.map(function (p) {
        var c = D.unresolvedByPrime[p];
        return { name: "p=" + p, v: c, text: String(c), bold: c === 0 && p === 2, tip: "p=" + p + ": 미결 " + c + "쌍 / " + comma(tot) + "쌍" };
      })
    });
  }

  function init() {
    if (typeof RESULTS === "undefined") return;
    rho(); map(RESULTS); share(RESULTS); length(RESULTS); unres(RESULTS);
  }
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", init); else init();
})();
