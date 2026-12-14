// "직접 해 보기" panel. Runs BetaEngine.expand in a Web Worker; falls back to the main thread
// when the browser refuses the worker (e.g. Chrome blocks importScripts of file:// URLs).
(function () {
  var $ = function (id) { return document.getElementById(id); };
  var preset = $("ti-preset"), customWrap = $("ti-custom-wrap"), runBtn = $("ti-run"), cancelBtn = $("ti-cancel");
  var prog = $("ti-progress"), warn = $("ti-warn"), badge = $("ti-badge"), summary = $("ti-summary"), digitsEl = $("ti-digits"), canvas = $("ti-walk");
  var KIND = { integer: "정수 진법", pisot: "피조 수", salem: "살렘 수", other: "피조 수도 살렘 수도 아님" };
  var engineURL = new URL(document.querySelector("script[src*=engine]").getAttribute("src"), document.baseURI).href;
  var workerOK = true, worker = null, maxSteps = 1;

  preset.addEventListener("change", function () {
    customWrap.hidden = preset.value !== "custom";
    if (preset.value !== "custom") $("ti-coeffs").value = preset.value;
  });

  function readInteger(value, label) {
    var n = Number(value);
    if (!/^[+-]?\d+$/.test(value.trim()) || !Number.isSafeInteger(n)) {
      throw label + " 입력란에는 소수점이나 지수 표기 없이 ±9,007,199,254,740,991 범위의 정수를 입력하세요.";
    }
    return n;
  }

  function evaluate(coeffs, x) {
    return coeffs.reduce(function (value, c) { return value * x + c; }, 0n);
  }

  function magnitude(n) { return n < 0n ? -n : n; }

  function signedDivisors(n) {
    n = magnitude(n);
    var divisors = [];
    // Number remainders are exact for safe integers; large evaluations need BigInt.
    var safe = n <= BigInt(Number.MAX_SAFE_INTEGER), m = safe ? Number(n) : n;
    var limit = Math.floor(Math.sqrt(Number(n)));
    if (BigInt(limit + 1) ** 2n <= n) limit++;
    for (var i = 1; i <= limit; i++) {
      var divisor = safe ? i : BigInt(i);
      if (m % divisor !== (safe ? 0 : 0n)) continue;
      var small = BigInt(divisor), large = BigInt(m / divisor);
      divisors.push(small, -small);
      if (small !== large) divisors.push(large, -large);
    }
    return divisors;
  }

  function hasQuadraticFactor(coeffs, linear, constant) {
    var remainder = coeffs.slice();
    for (var i = 0; i < remainder.length - 2; i++) {
      remainder[i + 1] -= remainder[i] * linear;
      remainder[i + 2] -= remainder[i] * constant;
    }
    return remainder[remainder.length - 2] === 0n && remainder[remainder.length - 1] === 0n;
  }

  function isIrreducible(coeffs) {
    var degree = coeffs.length - 1;
    if (degree === 1) return true;
    var poly = coeffs.map(BigInt), constant = poly[degree];
    var atOne = evaluate(poly, 1n), atMinusOne = evaluate(poly, -1n);
    if (constant === 0n || atOne === 0n || atMinusOne === 0n) return false;
    // By Gauss's lemma a reducible monic polynomial of degree 2–5 has a
    // monic integer factor of degree 1 or 2. Check all candidates exactly.
    var constants = signedDivisors(constant);
    if (constants.some(function (r) { return evaluate(poly, r) === 0n; })) return false;
    if (degree < 4) return true;

    // For q(x) = x² + ux + v, v divides f(0) and q(t) divides f(t).
    // At t = ±1 those two divisor choices determine u.
    var t = magnitude(atOne) <= magnitude(atMinusOne) ? 1n : -1n;
    var values = signedDivisors(t === 1n ? atOne : atMinusOne);
    return !constants.some(function (v) {
      return values.some(function (value) { return hasQuadraticFactor(poly, (value - 1n - v) * t, v); });
    });
  }

  function readInput() {
    var custom = preset.value === "custom";
    var coeffs = (custom ? $("ti-coeffs").value : preset.value).trim().split(/\s*,\s*|\s+/).map(function (value) {
      return readInteger(value, "계수");
    });
    if (coeffs.length < 2 || coeffs[0] !== 1) throw "계수는 두 개 이상이어야 하고, 최고차항 계수는 1이어야 합니다.";
    var num = readInteger($("ti-num").value, "분자"), den = readInteger($("ti-den").value, "분모");
    var max = readInteger($("ti-max").value, "단계 한도");
    if (den < 1 || num < 0 || num >= den) throw "분수는 0 ≤ 분자 < 분모를 만족해야 합니다.";
    if (max < 1 || max > 1e8) throw "단계 한도는 1 이상 100,000,000 이하로 정합니다.";
    if (custom && coeffs.length > 6) throw "직접 입력에서는 기약성을 확인할 수 있는 5차 이하의 최소다항식만 사용할 수 있습니다.";
    if (custom && !isIrreducible(coeffs)) throw "직접 입력에는 유리수 계수로 더 낮은 차수의 곱으로 나뉘지 않는 기약 최소다항식이 필요합니다.";
    return { coeffs: coeffs, num: num, den: den, maxSteps: max, digitsShown: 100, walkPoints: 2000 };
  }

  function setProgress(p) {
    var f = typeof p === "number" ? (p <= 1 ? p : p / maxSteps) : p && (p.fraction != null ? p.fraction : (p.stepsUsed || p.steps || 0) / maxSteps);
    if (isFinite(f)) prog.value = Math.min(1, f);
  }
  function busy(on) { runBtn.disabled = on; cancelBtn.disabled = !on || !worker; if (on) { prog.value = 0; prog.removeAttribute("value"); } }

  function show(res, kind) {
    badge.textContent = KIND[kind] || kind; badge.className = "badge " + kind;
    summary.textContent = res.found
      ? "β ≈ " + Number(res.beta).toFixed(6) + " · " + (Number(res.preperiod) + 1) + "번째 자리부터 반복 · 반복 길이 " + res.period
      : "β ≈ " + Number(res.beta).toFixed(6) + " · " + Number(res.stepsUsed).toLocaleString() + "단계 안에서는 반복을 찾지 못함";
    var ds = res.digits.map(String), sep = ds.some(function (d) { return d.length > 1; }) ? "," : "";
    var a = res.found ? Number(res.preperiod) : Infinity, b = res.found ? a + Number(res.period) : Infinity;
    digitsEl.innerHTML = "앞 " + ds.length + "자리: 0." + ds.map(function (d, i) {
      return i >= a && i < b ? '<span class="rep">' + d + "</span>" : d;
    }).join(sep) + (res.found && b > ds.length ? " (반복 부분이 100자리 밖으로 이어짐)" : "");
    drawOrbit(res.walk || []);
    prog.value = 1;
  }

  function drawOrbit(pts) {
    var ctx = canvas.getContext("2d"), W = canvas.width, Hh = canvas.height;
    ctx.clearRect(0, 0, W, Hh);
    if (!pts.length) return;
    var xs = pts.map(function (p) { return +p[0]; }), ys = pts.map(function (p) { return +p[1]; });
    var x0 = Math.min.apply(null, xs), x1 = Math.max.apply(null, xs), y0 = Math.min.apply(null, ys), y1 = Math.max.apply(null, ys);
    var span = Math.max(x1 - x0, y1 - y0) || 1, pad = 16, s = (W - 2 * pad) / span;
    var cx = (x0 + x1) / 2, cy = (y0 + y1) / 2;
    pts.forEach(function (p, i) {
      ctx.fillStyle = "rgba(31,79,191," + (0.25 + 0.75 * i / pts.length) + ")";
      ctx.fillRect(W / 2 + (p[0] - cx) * s - 1.5, Hh / 2 - (p[1] - cy) * s - 1.5, 3, 3);
    });
    ctx.fillStyle = "#c62828"; ctx.beginPath(); ctx.arc(W / 2 + (pts[0][0] - cx) * s, Hh / 2 - (pts[0][1] - cy) * s, 4, 0, 7); ctx.fill();
  }

  function translateEngineError(raw) {
    var s = String(raw || "");
    if (/largest real root of the polynomial must be > 1/i.test(s)) {
      return "이 방정식에는 진법의 밑으로 쓸 수 있는 1보다 큰 실수 해가 없습니다(예: x²−x+1=0은 실수 해가 없음). 1보다 큰 실근이 있는 다항식을 입력해 주세요. (예: 황금비 1,-1,-1 / 4차 살렘 수 1,-8,4,-8,1)";
    }
    if (/integer base must be >= 2/i.test(s)) {
      return "정수 진법의 밑은 2 이상이어야 합니다. (예: 10진법은 1,-10, 2진법은 1,-2)";
    }
    if (/beta is rational/i.test(s)) {
      return "이 다항식의 해는 유리수(정수)입니다. 정수 진법은 1차식(예: 10진법은 1,-10)으로 입력해 주세요.";
    }
    if (/could not bracket beta/i.test(s)) {
      return "1보다 큰 유일한 실수 해를 분리하지 못했습니다. 더 낮은 차수의 곱으로 나뉘지 않고 1보다 큰 실근을 가진 최소다항식을 입력해 주세요.";
    }
    if (/precision cap reached|precision too low/i.test(s)) {
      return "정밀도 한도에 도달해 자리 숫자를 확정하지 못했습니다. 다항식이 기약 최소다항식인지 확인해 주세요.";
    }
    if (/polynomial must be monic/i.test(s)) {
      return "최고차항(가장 높은 차수)의 계수는 1이어야 합니다.";
    }
    if (/coeffs must be an array/i.test(s)) {
      return "계수는 두 개 이상 입력해야 합니다.";
    }
    if (/den must be > 0|need 0 <= num < den/i.test(s)) {
      return "분수는 0 ≤ 분자 < 분모(분모 ≥ 1)를 만족해야 합니다.";
    }
    if (/must be an integer/i.test(s)) {
      return "정수만 입력할 수 있습니다.";
    }
    return s;
  }

  function fail(msg) { busy(false); worker = null; summary.textContent = "오류: " + translateEngineError(msg); badge.textContent = ""; badge.className = "badge"; }

  function runMain(opts, kind) {
    warn.hidden = false;
    warn.textContent = "이 브라우저는 파일로 연 페이지에서 백그라운드 계산(Web Worker)을 막는다. 화면에서 직접 계산하므로 계산 중에는 화면이 멈추고 취소할 수 없다. 단계 한도를 작게 잡을 것.";
    setTimeout(function () { // let the warning paint first
      try { opts.onProgress = setProgress; show(BetaEngine.expand(opts), kind); } catch (e) { fail(String(e)); return; }
      busy(false);
    }, 30);
  }

  function runWorker(opts, kind) {
    var src = (BetaEngine.source ? "self.BetaEngine=" + BetaEngine.source + "();" : "importScripts(" + JSON.stringify(engineURL) + ");") +
      "onmessage=function(e){var o=e.data;o.onProgress=function(p){postMessage({progress:p})};" +
      "try{postMessage({result:BetaEngine.expand(o)})}catch(err){postMessage({error:String(err)})}};";
    try { worker = new Worker(URL.createObjectURL(new Blob([src], { type: "text/javascript" }))); }
    catch (e) { workerOK = false; return runMain(opts, kind); }
    busy(true);
    var gotMessage = false;
    worker.onmessage = function (e) {
      gotMessage = true;
      var m = e.data;
      if (m.progress != null) return setProgress(m.progress);
      worker.terminate(); worker = null; busy(false);
      if (m.error) return fail(m.error);
      show(m.result, kind);
    };
    worker.onerror = function (e) { // importScripts refused before any message: switch to the main thread
      e.preventDefault(); worker.terminate(); worker = null;
      if (!gotMessage) { workerOK = false; busy(true); runMain(opts, kind); } else fail(e.message || "작업자 오류");
    };
    worker.postMessage(opts);
  }

  runBtn.addEventListener("click", function () {
    var opts;
    try { opts = readInput(); } catch (msg) { return fail(msg); }
    if (typeof BetaEngine === "undefined") return fail("계산 엔진(js/engine.js)을 불러오지 못했다.");
    var kind;
    try { kind = BetaEngine.classify(opts.coeffs); } catch (e) { return fail(String(e)); }
    maxSteps = opts.maxSteps; summary.textContent = "계산 중…"; digitsEl.textContent = "";
    busy(true);
    if (workerOK) runWorker(opts, kind); else runMain(opts, kind);
  });
  cancelBtn.addEventListener("click", function () {
    if (worker) { worker.terminate(); worker = null; }
    busy(false); prog.value = 0; summary.textContent = "취소함";
  });
})();
