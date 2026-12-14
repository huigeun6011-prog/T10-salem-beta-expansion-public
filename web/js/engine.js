// Exact greedy beta-expansion engine. Classic script (UMD): Node `require`, browser/Worker `self.BetaEngine`.
// State x_k = (1/n) * sum c_i beta^i with BigInt c_i; only floor(beta*x) needs real arithmetic,
// and it is decided by a float path with a proven error margin or, failing that, BigInt interval arithmetic.
(function (root, factory) {
  var api = factory();
  // Lets a page opened from file:// build a Blob Worker without importScripts (Chrome blocks that).
  api.source = '(' + factory + ')';
  if (typeof module === 'object' && module.exports) module.exports = api;
  else root.BetaEngine = api;
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  // Moduli within this distance of 1 count as "on the unit circle" in classify() and walk-conjugate choice.
  var UNIT_TOL = 1e-6;
  var REAL_TOL = 1e-7; // |im| below this (relative to modulus) counts as a real root
  var SAFE = 2n ** 53n;
  var MAX_BITS = 1 << 16; // precision cap; only hit if m is not irreducible (then digits can be undecidable this way)

  function toBig(v, name) {
    if (typeof v === 'bigint') return v;
    if (typeof v === 'number' && Number.isInteger(v)) return BigInt(v);
    if (typeof v === 'string' && /^-?\d+$/.test(v.trim())) return BigInt(v.trim());
    throw new Error(name + ' must be an integer, got ' + String(v));
  }

  function parseCoeffs(coeffs) {
    if (!Array.isArray(coeffs) || coeffs.length < 2) throw new Error('coeffs must be an array of degree >= 1 (at least 2 entries)');
    var c = coeffs.map(function (v, i) { return toBig(v, 'coeffs[' + i + ']'); });
    if (c[0] !== 1n) throw new Error('polynomial must be monic (leading coefficient 1)');
    return c;
  }

  // ---------- float roots (Durand-Kerner) ----------
  function roots(coeffs) {
    var c = parseCoeffs(coeffs).map(Number);
    var d = c.length - 1;
    if (d === 1) return [[-c[1], 0]];
    var R = 1;
    for (var i = 1; i <= d; i++) R = Math.max(R, 1 + Math.abs(c[i]));
    var zr = [], zi = [];
    for (var k = 0; k < d; k++) { // distinct non-symmetric starting points
      var ang = 2 * Math.PI * k / d + 0.4;
      zr.push(R * Math.cos(ang)); zi.push(R * Math.sin(ang));
    }
    for (var it = 0; it < 2000; it++) {
      var moved = 0;
      for (k = 0; k < d; k++) {
        var pr = 1, pi = 0; // Horner p(z)
        for (i = 1; i <= d; i++) { var t = pr * zr[k] - pi * zi[k] + c[i]; pi = pr * zi[k] + pi * zr[k]; pr = t; }
        var qr = 1, qi = 0; // prod (z_k - z_j)
        for (var j = 0; j < d; j++) if (j !== k) {
          var dr = zr[k] - zr[j], di = zi[k] - zi[j];
          var t2 = qr * dr - qi * di; qi = qr * di + qi * dr; qr = t2;
        }
        var den = qr * qr + qi * qi;
        var wr = (pr * qr + pi * qi) / den, wi = (pi * qr - pr * qi) / den;
        zr[k] -= wr; zi[k] -= wi;
        moved = Math.max(moved, Math.hypot(wr, wi));
      }
      if (moved < 1e-15 * R) break;
    }
    var out = zr.map(function (r, k) {
      var im = Math.abs(zi[k]) < REAL_TOL * Math.max(1, Math.hypot(r, zi[k])) ? 0 : zi[k];
      return [r, im];
    });
    // beta (largest real root) first, rest by modulus descending
    var bi = -1;
    out.forEach(function (z, k) { if (z[1] === 0 && (bi < 0 || z[0] > out[bi][0])) bi = k; });
    var rest = out.filter(function (_, k) { return k !== bi; })
      .sort(function (a, b) { return Math.hypot(b[0], b[1]) - Math.hypot(a[0], a[1]); });
    return bi < 0 ? rest : [out[bi]].concat(rest);
  }

  function largestRealRoot(rts) {
    if (!rts.length || rts[0][1] !== 0 || !(rts[0][0] > 1)) throw new Error('largest real root of the polynomial must be > 1');
    return rts[0][0];
  }

  function classify(coeffs) {
    var rts = roots(coeffs);
    largestRealRoot(rts);
    if (rts.length === 1) return 'integer';
    var mods = rts.slice(1).map(function (z) { return Math.hypot(z[0], z[1]); });
    if (mods.every(function (m) { return m < 1 - UNIT_TOL; })) return 'pisot';
    if (mods.every(function (m) { return m <= 1 + UNIT_TOL; }) && mods.some(function (m) { return m >= 1 - UNIT_TOL; })) return 'salem';
    return 'other';
  }

  // ---------- rigorous enclosure of beta ----------
  function floorDiv(a, b) { var q = a / b; return (a % b < 0n) ? q - 1n : q; } // b > 0

  // sign of m(N / 2^P), exact
  function signAt(c, N, P) {
    var S = 1n << BigInt(P), Sj = 1n, r = c[0];
    for (var j = 1; j < c.length; j++) { Sj *= S; r = r * N + c[j] * Sj; }
    return r > 0n ? 1 : r < 0n ? -1 : 0;
  }

  // L with beta in (L, L+1) / 2^P, by bisection from a float bracket checked by exact sign changes.
  // shortcut: "largest real root" is trusted from Durand-Kerner, only the bracket [a,b] is proven; fine for minimal polys with separated roots.
  function encloseBeta(c, betaF, P) {
    var k0 = Math.max(0, 50 - Math.ceil(Math.log2(betaF + 1)));
    var lo = BigInt(Math.floor(betaF * (1 - 1e-9) * 2 ** k0)), hi = BigInt(Math.ceil(betaF * (1 + 1e-9) * 2 ** k0)) + 1n;
    if (signAt(c, lo, k0) >= 0 || signAt(c, hi, k0) <= 0) throw new Error('could not bracket beta; is the polynomial irreducible with a simple largest real root > 1?');
    if (P > k0) { lo <<= BigInt(P - k0); hi <<= BigInt(P - k0); } else throw new Error('precision too low');
    while (hi - lo > 1n) {
      var mid = (lo + hi) >> 1n, s = signAt(c, mid, P);
      if (s === 0) throw new Error('beta is rational; use degree-1 polynomial for integer bases');
      if (s < 0) lo = mid; else hi = mid;
    }
    return lo;
  }

  // ---------- engine ----------
  function makeStepper(c, betaF, n) {
    var d = c.length - 1;
    var a = []; for (var i = 0; i < d; i++) a.push(c[d - i]); // a[i] = coefficient of t^i
    var nf = Number(n), useFloat = d > 1 && n <= SAFE;
    var P = 0, pLo, pHi, bp;

    function setPrecision(bits) {
      P = bits;
      var L = encloseBeta(c, betaF, P), S = 1n << BigInt(P), Pb = BigInt(P);
      pLo = [S]; pHi = [S];
      for (var i = 1; i < d; i++) {
        pLo.push((pLo[i - 1] * L) >> Pb);
        pHi.push((pHi[i - 1] * (L + 1n) + S - 1n) >> Pb);
      }
      var bf = Number(L >> BigInt(P - 60)) / 2 ** 60;
      bp = [1]; for (i = 1; i < d; i++) bp.push(bp[i - 1] * bf);
      return bf;
    }
    var betaExact = d === 1 ? Number(-c[1]) : setPrecision(128);

    function bitlen(v) { return (v < 0n ? -v : v).toString(2).length; }

    function floorBetaX(v) { // floor((1/n) sum v_i beta^i)
      if (d === 1) return floorDiv(v[0], n);
      if (useFloat) {
        var s = 0, M = 0, ok = true;
        for (var i = 0; i < d; i++) {
          if (v[i] > SAFE || v[i] < -SAFE) { ok = false; break; }
          var t = Number(v[i]) * bp[i]; s += t; M += Math.abs(t);
        }
        // Rounding error is below (4d+4)*2^-53*M for d <= 20; 1e-12*M leaves a wide margin.
        if (ok) {
          var e = (M * 1e-12) / nf, f1 = Math.floor(s / nf - e), f2 = Math.floor(s / nf + e);
          if (f1 === f2) return BigInt(f1);
        }
      }
      var need = 0; for (i = 0; i < d; i++) need = Math.max(need, bitlen(v[i]));
      if (P < need + 96) setPrecision(Math.ceil((need + 96) / 64) * 64);
      for (;;) {
        var lo = 0n, hi = 0n;
        for (i = 0; i < d; i++) {
          if (v[i] >= 0n) { lo += v[i] * pLo[i]; hi += v[i] * pHi[i]; }
          else { lo += v[i] * pHi[i]; hi += v[i] * pLo[i]; }
        }
        var D = n << BigInt(P), k1 = floorDiv(lo, D), k2 = floorDiv(hi, D);
        if (k1 === k2) return k1;
        if (P * 2 > MAX_BITS) throw new Error('precision cap reached deciding a digit; is the polynomial irreducible?');
        setPrecision(P * 2);
      }
    }

    // returns digit, writes next state into a new array
    function step(x) {
      var top = x[d - 1], v = new Array(d);
      v[0] = -top * a[0];
      for (var i = 1; i < d; i++) v[i] = x[i - 1] - top * a[i];
      var k = floorBetaX(v);
      v[0] -= k * n;
      return { next: v, digit: k };
    }
    return { step: step, beta: betaExact };
  }

  function eq(x, y) { for (var i = 0; i < x.length; i++) if (x[i] !== y[i]) return false; return true; }

  function expand(opts) {
    var c = parseCoeffs(opts.coeffs);
    var num = toBig(opts.num, 'num'), den = toBig(opts.den, 'den');
    if (den <= 0n) throw new Error('den must be > 0');
    if (num < 0n || num >= den) throw new Error('need 0 <= num < den');
    var maxSteps = opts.maxSteps == null ? 1e6 : opts.maxSteps;
    var digitsShown = opts.digitsShown == null ? 100 : opts.digitsShown;
    var walkPoints = opts.walkPoints == null ? 2000 : opts.walkPoints;
    var statesShown = opts.statesShown || 0, states = [];
    var onProgress = opts.onProgress;
    var d = c.length - 1;

    var rts = roots(c);
    var betaF = largestRealRoot(rts);
    if (d === 1 && c[1] >= -1n) throw new Error('integer base must be >= 2');
    var st = makeStepper(c, betaF, den);

    // walk conjugate: a unit-circle root for Salem, else the largest-modulus conjugate other than beta
    var z = null;
    if (d > 1) {
      var others = rts.slice(1);
      z = others.find(function (w) { return Math.abs(Math.hypot(w[0], w[1]) - 1) <= UNIT_TOL && w[1] > 0; }) || others[0];
    }
    var zp = []; // z^i
    if (z) { zp.push([1, 0]); for (var i = 1; i < d; i++) { var p = zp[i - 1]; zp.push([p[0] * z[0] - p[1] * z[1], p[0] * z[1] + p[1] * z[0]]); } }
    var nf = Number(den), walk = [], digits = [];
    function record(x, k) {
      if (!z || k >= walkPoints) return;
      var re = 0, im = 0;
      for (var i = 0; i < d; i++) { var ci = Number(x[i]); re += ci * zp[i][0]; im += ci * zp[i][1]; }
      walk.push([re / nf, im / nf]);
    }

    var total = 0;
    function T(x) {
      var r = st.step(x);
      if (++total % 50000 === 0 && onProgress) onProgress(total);
      return r;
    }

    var x0 = [num]; for (i = 1; i < d; i++) x0.push(0n);
    record(x0, 0);
    // Brent phase 1: hare walks x_1, x_2, ... in order, so digits/walk are recorded along the way.
    var steps = 0;
    function advance(x) {
      var r = T(x);
      if (states.length < statesShown) states.push({ k: steps, c: x.map(String), digit: Number(r.digit) });
      steps++;
      if (digits.length < digitsShown) digits.push(Number(r.digit));
      record(r.next, steps);
      return r.next;
    }
    var tort = x0, hare = advance(x0), power = 1, lam = 1, found = true;
    while (!eq(tort, hare)) {
      if (steps >= maxSteps) { found = false; break; }
      if (power === lam) { tort = hare; power *= 2; lam = 0; }
      hare = advance(hare); lam++;
    }
    var mu = null;
    if (found) { // phase 2: exact preperiod
      tort = x0; hare = x0;
      for (i = 0; i < lam; i++) hare = T(hare).next;
      mu = 0;
      while (!eq(tort, hare)) { tort = T(tort).next; hare = T(hare).next; mu++; }
      // short orbits: fill the shown digits from the cycle (d_k = d_{k-period} for k > preperiod)
      while (digits.length < digitsShown) digits.push(digits[digits.length - lam]);
    }
    var out = {
      beta: st.beta, digits: digits, found: found,
      preperiod: found ? mu : null, period: found ? lam : null,
      stepsUsed: steps, walk: walk, conjugates: rts
    };
    if (statesShown > 0) out.states = states;
    return out;
  }

  return { expand: expand, roots: roots, classify: classify };
});
