/* Unsolved Science — precision SVG gauges.
   Motion language is inspired by Sakuga VFX (spring settle, tactile ticks,
   a single traveling sheen) but kept strictly in the site's Apple + Tesla
   register: monochrome surfaces, rose/crimson + emerald accents, no clutter. */
(function (global) {
  "use strict";

  var CX = 100, CY = 108, R = 74;
  var A0 = (135 * Math.PI) / 180;
  var SWEEP = (270 * Math.PI) / 180;
  var TICKS = 31;
  var uid = 0;
  var reduced = !!(global.matchMedia && global.matchMedia("(prefers-reduced-motion: reduce)").matches);

  function nextId() {
    uid += 1;
    return "ug" + uid + "-" + Math.floor(Math.random() * 1e5).toString(36);
  }

  function polar(cx, cy, r, a) {
    return [cx + r * Math.cos(a), cy + r * Math.sin(a)];
  }

  function arcPath(cx, cy, r, a0, a1) {
    if (a1 - a0 < 0.001) {
      var p = polar(cx, cy, r, a0);
      return "M " + p[0].toFixed(3) + " " + p[1].toFixed(3);
    }
    var s = polar(cx, cy, r, a0);
    var e = polar(cx, cy, r, a1);
    var large = Math.abs(a1 - a0) > Math.PI ? 1 : 0;
    return (
      "M " + s[0].toFixed(3) + " " + s[1].toFixed(3) +
      " A " + r + " " + r + " 0 " + large + " 1 " +
      e[0].toFixed(3) + " " + e[1].toFixed(3)
    );
  }

  function tickMarks() {
    var parts = [];
    var i, a, major, inner, outer, p0, p1;
    for (i = 0; i < TICKS; i++) {
      a = A0 + SWEEP * (i / (TICKS - 1));
      major = i % 5 === 0;
      inner = R + (major ? 6.2 : 8.2);
      outer = R + (major ? 13.5 : 11.2);
      p0 = polar(CX, CY, inner, a);
      p1 = polar(CX, CY, outer, a);
      parts.push(
        '<line class="us-gauge-tick' + (major ? " is-major" : "") +
        '" x1="' + p0[0].toFixed(2) + '" y1="' + p0[1].toFixed(2) +
        '" x2="' + p1[0].toFixed(2) + '" y2="' + p1[1].toFixed(2) + '" />'
      );
    }
    return parts.join("");
  }

  function esc(s) {
    return String(s == null ? "" : s)
      .replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;").replace(/'/g, "&#39;");
  }

  function clamp01(n) {
    n = Number(n);
    if (!isFinite(n)) return 0;
    return Math.max(0, Math.min(1, n));
  }

  function ratioOf(spec) {
    if (spec.ratio != null && isFinite(Number(spec.ratio))) return clamp01(spec.ratio);
    if (spec.value == null || !isFinite(Number(spec.value))) return 0;
    var max = Number(spec.max);
    if (!isFinite(max) || max <= 0) return 0;
    return clamp01(Number(spec.value) / max);
  }

  function displayOf(spec) {
    if (spec.display != null && spec.display !== "") return String(spec.display);
    if (spec.value == null || !isFinite(Number(spec.value))) return "—";
    return String(spec.value);
  }

  function svgMarkup(spec, id, ratio) {
    var track = arcPath(CX, CY, R, A0, A0 + SWEEP);
    var fillSweep = SWEEP * ratio;
    var fill = ratio > 0.001 ? arcPath(CX, CY, R, A0, A0 + fillSweep) : "";
    var sparkId = id + "-spark";
    var gradId = id + "-grad";
    var glowId = id + "-glow";
    var tone = spec.tone || "silver";
    var liveDot = spec.live
      ? '<span class="us-gauge-live" aria-hidden="true"></span>'
      : "";
    var sub = spec.sub
      ? '<div class="us-gauge-sub">' + esc(spec.sub) + "</div>"
      : "";
    var now = spec.value == null || !isFinite(Number(spec.value)) ? undefined : Number(spec.value);
    var max = Number(spec.max);
    var ariaMax = isFinite(max) && max > 0 ? String(max) : "1";
    var ariaNow = now == null ? "0" : String(now);
    var label = spec.label || "";
    var spark = "";
    if (fill && !reduced) {
      spark =
        '<circle class="us-gauge-spark" r="3.1" fill="url(#' + gradId + ')" filter="url(#' + glowId + ')">' +
          '<animateMotion dur="2.7s" begin="1.05s" repeatCount="indefinite" rotate="auto" keyTimes="0;0.12;1" keyPoints="0;0;1" calcMode="linear">' +
            '<mpath href="#' + sparkId + '" xlink:href="#' + sparkId + '"></mpath>' +
          "</animateMotion>" +
        "</circle>" +
        '<circle class="us-gauge-spark-core" r="1.35" fill="#fff">' +
          '<animateMotion dur="2.7s" begin="1.05s" repeatCount="indefinite" rotate="auto" keyTimes="0;0.12;1" keyPoints="0;0;1" calcMode="linear">' +
            '<mpath href="#' + sparkId + '" xlink:href="#' + sparkId + '"></mpath>' +
          "</animateMotion>" +
        "</circle>";
    }
    return (
      '<div class="us-gauge" data-tone="' + esc(tone) + '" data-id="' + esc(id) + '"' +
        (spec.live ? ' data-live="1"' : "") +
        ' style="--p:0" role="meter" aria-valuemin="0" aria-valuemax="' + esc(ariaMax) +
        '" aria-valuenow="' + esc(ariaNow) + '" aria-label="' + esc(label + (spec.sub ? " · " + spec.sub : "") + " · " + displayOf(spec)) + '">' +
        '<div class="us-gauge-dial">' +
          '<svg class="us-gauge-svg" viewBox="0 0 200 168" aria-hidden="true" focusable="false">' +
            "<defs>" +
              '<linearGradient id="' + gradId + '" x1="0" y1="1" x2="1" y2="0">' +
                '<stop class="us-g-a" offset="0%"/>' +
                '<stop class="us-g-b" offset="100%"/>' +
              "</linearGradient>" +
              '<filter id="' + glowId + '" x="-80%" y="-80%" width="260%" height="260%">' +
                '<feGaussianBlur stdDeviation="2.1" result="b"/>' +
                '<feMerge><feMergeNode in="b"/><feMergeNode in="SourceGraphic"/></feMerge>' +
              "</filter>" +
            "</defs>" +
            '<g class="us-gauge-ticks">' + tickMarks() + "</g>" +
            '<path class="us-gauge-track" d="' + track + '" fill="none"/>' +
            '<path class="us-gauge-fill us-gauge-glow" d="' + track + '" fill="none" stroke="url(#' + gradId + ')" filter="url(#' + glowId + ')"/>' +
            '<path class="us-gauge-fill" d="' + track + '" fill="none" stroke="url(#' + gradId + ')"/>' +
            (fill ? '<path class="us-gauge-sheen" d="' + fill + '" fill="none"/>' : "") +
            (fill ? '<path id="' + sparkId + '" class="us-gauge-spark-path" d="' + fill + '" fill="none"/>' : "") +
            spark +
          "</svg>" +
          '<div class="us-gauge-readout">' +
            '<div class="us-gauge-num" data-display="' + esc(displayOf(spec)) + '">' +
              (reduced || !/\d/.test(displayOf(spec)) ? esc(displayOf(spec)) : "0") +
            "</div>" +
          "</div>" +
        "</div>" +
        '<div class="us-gauge-label">' + liveDot + "<span>" + esc(label) + "</span></div>" +
        sub +
      "</div>"
    );
  }

  function bindLength(gauge) {
    var track = gauge.querySelector(".us-gauge-track");
    if (!track || !track.getTotalLength) return;
    var len = track.getTotalLength();
    if (!isFinite(len) || len <= 0) len = R * SWEEP;
    gauge.style.setProperty("--arc-len", len.toFixed(2));
  }

  function countUp(el, display, duration) {
    if (!el) return;
    var raw = String(display);
    if (reduced || !/\d/.test(raw)) { el.textContent = raw; return; }
    var m = raw.match(/^([^0-9\u2212\-]*)([0-9]{1,3}(?:[\s.,\u00a0\u202f]\d{3})+|[0-9]+(?:[.,]\d+)?)(.*)$/);
    if (!m) { el.textContent = raw; return; }
    var prefix = m[1];
    var body = m[2];
    var suffix = m[3];
    var decimal = /[.,]\d+$/.test(body);
    var target = decimal ? parseFloat(body.replace(",", ".")) : parseInt(body.replace(/[^\d]/g, ""), 10);
    if (!isFinite(target)) { el.textContent = raw; return; }
    var places = decimal ? (body.split(/[.,]/)[1] || "").length : 0;
    var start = performance.now();
    var step = function (now) {
      var k = Math.min(1, (now - start) / duration);
      var e = 1 - Math.pow(1 - k, 3);
      if (k > 0.78 && k < 0.92) e = Math.min(1.04, e * 1.02);
      var n = target * Math.min(1, e);
      if (k >= 1) { el.textContent = raw; return; }
      var shown;
      if (decimal) shown = n.toFixed(places);
      else {
        var rounded = Math.round(n);
        shown = String(rounded);
        if (target >= 1000) {
          try { shown = rounded.toLocaleString(); } catch (err) { /* keep */ }
        }
      }
      el.textContent = prefix + shown + suffix;
      requestAnimationFrame(step);
    };
    requestAnimationFrame(step);
  }

  function play(gauge, ratio, display, instant) {
    bindLength(gauge);
    var to = clamp01(ratio);
    if (instant || reduced || gauge.classList.contains("is-ready")) {
      gauge.style.transition = "none";
      gauge.style.setProperty("--p", String(to));
      gauge.classList.add("is-on", "is-ready");
      var num = gauge.querySelector(".us-gauge-num");
      if (num) num.textContent = display;
      requestAnimationFrame(function () { gauge.style.transition = ""; });
      return;
    }
    gauge.style.setProperty("--p", "0");
    gauge.classList.remove("is-on");
    requestAnimationFrame(function () {
      requestAnimationFrame(function () {
        gauge.classList.add("is-on");
        gauge.style.setProperty("--p", String(Math.min(1, to * 1.04)));
        setTimeout(function () {
          gauge.style.setProperty("--p", String(to));
          gauge.classList.add("is-ready");
        }, 920);
      });
    });
    countUp(gauge.querySelector(".us-gauge-num"), display, 1150);
  }

  function signature(specs) {
    return (specs || []).map(function (s) {
      return [s.tone, s.label, s.sub, s.live ? 1 : 0, displayOf(s), ratioOf(s).toFixed(3)].join("\t");
    }).join("|");
  }

  function mount(el, specs, opts) {
    if (!el) return;
    opts = opts || {};
    specs = specs || [];
    var sig = signature(specs);
    var instant = !!opts.instant || !!opts.played;
    if (el.getAttribute("data-gauge-sig") === sig && el.querySelector(".us-gauge")) {
      return;
    }
    var sameShape = el.querySelectorAll(".us-gauge").length === specs.length && specs.length > 0;
    if (sameShape && el.getAttribute("data-gauge-shape") === specs.map(function (s) { return (s.tone || "") + ":" + (s.label || ""); }).join("|")) {
      update(el, specs, { instant: el.classList.contains("is-gauges-ready") || instant });
      el.setAttribute("data-gauge-sig", sig);
      return;
    }
    var html = specs.map(function (spec) {
      return svgMarkup(spec, nextId(), ratioOf(spec));
    }).join("");
    el.innerHTML = html;
    el.classList.add("us-gauges");
    el.setAttribute("data-gauge-sig", sig);
    el.setAttribute("data-gauge-shape", specs.map(function (s) { return (s.tone || "") + ":" + (s.label || ""); }).join("|"));
    var nodes = el.querySelectorAll(".us-gauge");
    specs.forEach(function (spec, i) {
      play(nodes[i], ratioOf(spec), displayOf(spec), instant);
    });
    el.classList.add("is-gauges-ready");
  }

  function update(el, specs, opts) {
    if (!el) return;
    opts = opts || {};
    var nodes = el.querySelectorAll(".us-gauge");
    if (nodes.length !== (specs || []).length) {
      mount(el, specs, opts);
      return;
    }
    specs.forEach(function (spec, i) {
      var g = nodes[i];
      var ratio = ratioOf(spec);
      var display = displayOf(spec);
      g.setAttribute("data-tone", spec.tone || "silver");
      g.setAttribute("aria-valuenow", spec.value == null || !isFinite(Number(spec.value)) ? "0" : String(spec.value));
      if (isFinite(Number(spec.max)) && Number(spec.max) > 0) g.setAttribute("aria-valuemax", String(spec.max));
      var label = g.querySelector(".us-gauge-label span");
      if (label) label.textContent = spec.label || "";
      var sub = g.querySelector(".us-gauge-sub");
      if (spec.sub) {
        if (!sub) {
          sub = document.createElement("div");
          sub.className = "us-gauge-sub";
          g.appendChild(sub);
        }
        sub.textContent = spec.sub;
      } else if (sub) {
        sub.remove();
      }
      var fillPath = arcPath(CX, CY, R, A0, A0 + SWEEP * ratio);
      var sheen = g.querySelector(".us-gauge-sheen");
      var sparkPath = g.querySelector(".us-gauge-spark-path");
      if (sheen) sheen.setAttribute("d", ratio > 0.001 ? fillPath : arcPath(CX, CY, R, A0, A0));
      if (sparkPath) sparkPath.setAttribute("d", ratio > 0.001 ? fillPath : arcPath(CX, CY, R, A0, A0));
      var num = g.querySelector(".us-gauge-num");
      if (num) num.setAttribute("data-display", display);
      play(g, ratio, display, opts.instant || g.classList.contains("is-ready"));
    });
    el.setAttribute("data-gauge-sig", signature(specs));
  }

  global.UnsolvedGauges = {
    mount: mount,
    update: update,
    ratioOf: ratioOf,
    reduced: reduced
  };
})(window);
