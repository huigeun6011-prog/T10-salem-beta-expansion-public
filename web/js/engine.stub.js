// FAKE engine for UI testing only. Float arithmetic; results are NOT exact.
// The real engine is web/js/engine.js (Implementer). Do not reference this from index.html.
var BetaEngine = (function () {
  function cmul(a, b) { return [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]]; }
  function cdiv(a, b) { var d = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; }
  function roots(c) { // Durand-Kerner
    var n = c.length - 1, z = [], i, j, k;
    for (i = 0; i < n; i++) z.push([Math.cos(2 * Math.PI * i / n + 0.4) * 1.3, Math.sin(2 * Math.PI * i / n + 0.4) * 1.3]);
    for (k = 0; k < 500; k++) for (i = 0; i < n; i++) {
      var p = [c[0], 0];
      for (j = 1; j <= n; j++) p = [p[0] * z[i][0] - p[1] * z[i][1] + c[j], p[0] * z[i][1] + p[1] * z[i][0]];
      var q = [c[0], 0];
      for (j = 0; j < n; j++) if (j !== i) q = cmul(q, [z[i][0] - z[j][0], z[i][1] - z[j][1]]);
      var w = cdiv(p, q); z[i] = [z[i][0] - w[0], z[i][1] - w[1]];
    }
    return z;
  }
  function beta(c) { return roots(c).filter(function (r) { return Math.abs(r[1]) < 1e-9; }).reduce(function (m, r) { return Math.max(m, r[0]); }, -Infinity); }
  function classify(c) {
    if (c.length === 2) return "integer";
    var b = beta(c), m = roots(c).filter(function (r) { return Math.abs(r[0] - b) > 1e-9 || Math.abs(r[1]) > 1e-9; }).map(function (r) { return Math.hypot(r[0], r[1]); });
    if (m.every(function (v) { return v < 1 - 1e-7; })) return "pisot";
    if (m.every(function (v) { return v < 1 + 1e-7; })) return "salem";
    return "other";
  }
  function expand(o) {
    var c = o.coeffs, b = beta(c), x = o.num / o.den, max = o.maxSteps || 1e6, shown = o.digitsShown || 100, wp = o.walkPoints || 2000;
    var seen = new Map(), digits = [], walk = [], k;
    if (c.length === 2) { // integer base: exact remainders
      var B = -c[1], r = o.num;
      for (k = 0; k < max; k++) {
        if (seen.has(r)) { var i0 = seen.get(r); while (digits.length < shown) { digits.push(digits[i0 + (digits.length - i0) % (k - i0)]); } return done(true, i0, k - i0); }
        seen.set(r, k); if (walk.length < wp) walk.push([r / o.den, 0]);
        var dd = Math.floor(B * r / o.den); if (digits.length < shown) digits.push(dd); r = B * r - o.den * dd;
      }
      return done(false, null, null);
    }
    for (k = 0; k < max; k++) {
      var key = x.toFixed(10);
      if (seen.has(key)) { var i = seen.get(key); return done(true, i, k - i); }
      seen.set(key, k);
      if (walk.length < wp) walk.push([x * Math.cos(k * 2.4), x * Math.sin(k * 2.4)]);
      var y = b * x, d = Math.floor(y + 1e-12); if (digits.length < shown) digits.push(d);
      x = Math.max(0, y - d);
      if (o.onProgress && k % 50000 === 0) o.onProgress(k);
    }
    return done(false, null, null);
    function done(f, pre, per) {
      return { beta: b, digits: digits, found: f, preperiod: pre, period: per, stepsUsed: k, walk: walk,
        conjugates: roots(c).filter(function (r) { return Math.abs(r[0] - b) > 1e-9 || Math.abs(r[1]) > 1e-9; }) };
    }
  }
  return { expand: expand, roots: roots, classify: classify };
})();
