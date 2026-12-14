// Page wiring: math rendering, table of contents, symbol tooltips, reference popovers.
var MATH_OPTS = {
  delimiters: [{ left: "\\[", right: "\\]", display: true }, { left: "$", right: "$", display: false }],
  throwOnError: false
};
function renderMath(el) { renderMathInElement(el, MATH_OPTS); }

renderMath(document.getElementById("paper"));

// Table of contents from section headings.
(function () {
  var list = document.getElementById("toc-list"), links = [];
  document.querySelectorAll("main section > h2, main section > h3").forEach(function (h) {
    var sec = h.parentElement; if (!sec.id) return;
    var li = document.createElement("li"), a = document.createElement("a");
    if (h.tagName === "H3") li.className = "sub";
    if (sec.classList.contains("track-lay")) li.classList.add("track-lay");
    if (sec.classList.contains("track-expert")) li.classList.add("track-expert");
    a.href = "#" + sec.id; a.innerHTML = h.innerHTML; // keeps rendered math (textContent would duplicate KaTeX source)
    li.appendChild(a); list.appendChild(li); links.push([sec, a]);
  });
  var io = new IntersectionObserver(function () {
    var cur = null;
    links.forEach(function (l) { if (l[0].offsetParent !== null && l[0].getBoundingClientRect().top < 120) cur = l[1]; l[1].classList.remove("active"); });
    if (cur) cur.classList.add("active");
  }, { rootMargin: "0px 0px -70% 0px" });
  links.forEach(function (l) { io.observe(l[0]); });
})();

// One shared popover for symbol tooltips and reference previews.
(function () {
  var pop = document.getElementById("pop"), owner = null, hideTimer = null;

  function show(el, html, big) {
    clearTimeout(hideTimer);
    owner = el; pop.innerHTML = html; pop.className = big ? "big" : "";
    renderMath(pop); pop.hidden = false;
    el.setAttribute("aria-describedby", "pop");
    var r = el.getBoundingClientRect(), w = pop.offsetWidth, h = pop.offsetHeight;
    var left = Math.min(Math.max(8, r.left + window.scrollX), window.scrollX + document.documentElement.clientWidth - w - 8);
    var top = r.bottom + window.scrollY + 6;
    if (r.bottom + h + 12 > window.innerHeight && r.top > h + 12) top = r.top + window.scrollY - h - 6;
    pop.style.left = left + "px"; pop.style.top = top + "px";
  }
  function hide() { if (owner) owner.removeAttribute("aria-describedby"); owner = null; pop.hidden = true; }
  function hideSoon() { hideTimer = setTimeout(hide, 180); }
  pop.addEventListener("mouseenter", function () { clearTimeout(hideTimer); });
  pop.addEventListener("mouseleave", hideSoon);
  document.addEventListener("keydown", function (e) { if (e.key === "Escape") hide(); });
  document.addEventListener("click", function (e) { if (owner && !owner.contains(e.target) && !pop.contains(e.target)) hide(); });

  function symHtml(el) { return GLOSSARY[el.dataset.sym] || "(설명 없음)"; }
  function refHtml(el) {
    var t = document.getElementById(el.getAttribute("href").slice(1));
    if (!t) return "(찾을 수 없음)";
    var c = t.cloneNode(true);
    c.removeAttribute("id"); c.querySelectorAll("[id]").forEach(function (n) { n.removeAttribute("id"); });
    if (t.tagName === "FIGURE") { // figures are interactive; preview caption only
      return t.querySelector("figcaption").innerHTML;
    }
    if (t.tagName === "SECTION") { // sections: heading + first paragraph matching active track
      var track = document.body.classList.contains("track-expert") ? ".track-expert" : ".track-lay";
      var p = t.querySelector(":scope > " + track + " p")
        || t.querySelector(":scope > p:not(.track-lay):not(.track-expert)")
        || t.querySelector(track + " p")
        || t.querySelector("p");
      return "<b>" + t.querySelector("h2,h3").innerHTML + "</b>" + (p ? p.outerHTML : "");
    }
    return c.innerHTML;
  }
  function wire(el, htmlFn, big, isLink) {
    if (!isLink) { el.tabIndex = 0; el.setAttribute("role", "button"); el.setAttribute("aria-label", "기호 설명: " + el.textContent.trim()); }
    el.addEventListener("mouseenter", function () { show(el, htmlFn(el), big); });
    el.addEventListener("mouseleave", hideSoon);
    el.addEventListener("focus", function () { show(el, htmlFn(el), big); });
    el.addEventListener("blur", hideSoon);
    if (!isLink) el.addEventListener("click", function (e) { e.stopPropagation(); owner === el && !pop.hidden ? hide() : show(el, htmlFn(el), big); });
  }
  document.querySelectorAll(".sym").forEach(function (el) { wire(el, symHtml, false, false); });
  document.querySelectorAll("a.ref").forEach(function (el) {
    wire(el, refHtml, true, true);
    el.addEventListener("click", function () {
      hide();
      var t = document.getElementById(el.getAttribute("href").slice(1));
      if (t) { t.classList.remove("flash"); void t.offsetWidth; t.classList.add("flash"); }
    });
  });
})();

// Reader track toggle; the choice is remembered in localStorage (may be unavailable on file://).
(function () {
  var KEY = "t10-track", btns = document.querySelectorAll("#track-bar button");
  function set(t) {
    document.body.classList.remove("track-lay", "track-expert"); document.body.classList.add("track-" + t);
    btns.forEach(function (b) { b.setAttribute("aria-pressed", b.dataset.track === t); });
  }
  var t = "expert";
  try { t = localStorage.getItem(KEY) === "lay" ? "lay" : "expert"; } catch (e) {}
  set(t);
  btns.forEach(function (b) {
    b.addEventListener("click", function () { set(b.dataset.track); try { localStorage.setItem(KEY, b.dataset.track); } catch (e) {} });
  });
})();
