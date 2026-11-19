// The page #/thesis-game (content/overview/thesis-game.md): the cutting game of chapters 4 and 5 of
// the master's thesis of Wang Zhihong (East China Normal University, 2022), for osp(2|2m) with the
// simple roots of type C and β = δ_0 + δ_1. The guide places the widgets with lines
// `{{game:<kind> m=<m> <options>}}`:
//   paths      the hairpin; click two vertices to see the root of the sub-path between them;
//   cutter     click the edges to cut them: the pieces, the class, the common cuts and the PBW
//              monomial; option `chain`: the term of the chain-sum formula, A_e on every edge;
//   classes    every class of cuts (= the PBW basis of the weight space), with the flips;
//   equations  the equations "dig a hole at a simple root", with their computed coefficients;
//   play       the game; option `columns`: the classes arranged, and the steps taken, column by
//              column as in Lemma 5.2 of the thesis, with the numbers of connections (u, v).
// Data: content/thesis-game/game_m<m>.json (m = 1, …, 4), computed by LeanProver's script (exact
// computation in the Verma module with the PBW basis of the convex order; root vectors are the
// matrices of the Lean definitions). Fields: `vertices` (the path α_0, α_1, …, α_m, …, α_1 with
// `simple`, `row` top/turn/bottom, `column`), `edges` (edge j joins vertices j and j+1; `A` the
// linear form of the chain-sum formula, `point` its position on the chain), `classes` (one per PBW
// basis element: `cuts` a representative set of cut edges, `all_cuts` all of them, `roots`,
// `roots_alpha`, `pbw`), `init` (the class "everything cut"), `equations` (`simple`, `hole` the
// vertex dug out, `cuts` the cut edges of the hole graph, `G0` the class with α on its own,
// `others` the classes with α joined to a neighbour, `coefficients` class → computed coefficient)
// and `play.rounds` (a winning play, round by round).
import { tr } from "./i18n.js";
import { escapeHTML, renderMathText } from "./markdown.js";
import "./thesis-game.css";

const loaders = import.meta.glob("../content/thesis-game/game_m*.json", { import: "default" });
const cache = new Map();
function loadGame(m) {
  const key = `../content/thesis-game/game_m${m}.json`;
  if (!cache.has(key)) cache.set(key, loaders[key] ? loaders[key]().then(prepare) : Promise.reject(new Error(`no data for m = ${m}`)));
  return cache.get(key);
}
const MS = [1, 2, 3, 4];

// For m = 2 the classes carry the numbers of the figure of the thesis (p. 38, PDF p. 52), so that
// its worked example can be followed here; for the other m the numbers are those of the data
// (from the most pieces to the fewest).
const THESIS_M2 = { 0: 0, 1: 2, 2: 1, 3: 5, 4: 4, 5: 3, 6: 6 };

const SUB = "₀₁₂₃₄₅₆₇₈₉";
const sub = n => String(n).split("").map(d => SUB[Number(d)] ?? d).join("");
const math = tex => renderMathText(`\\(${tex}\\)`);
/** Renders the formulas \\( … \\) of an interface text (the rest is trusted HTML). */
const mt = text => text.replace(/\\\((.+?)\\\)/g, (_, tex) => math(tex));
const keyOf = cuts => [...cuts].sort((a, b) => a - b).join(",");

/** Derived data: labels, the class of every cut set, columns and (u, v) of Lemma 5.2. */
function prepare(game) {
  const m = game.m;
  game.label = id => (m === 2 ? THESIS_M2[id] : id);
  game.order = game.classes.map(cls => cls.id).sort((a, b) => game.label(a) - game.label(b));
  game.classOfCut = new Map();
  for (const cls of game.classes) for (const cuts of cls.all_cuts) game.classOfCut.set(keyOf(cuts), cls.id);
  // An edge joins columns c − 1 and c; `edgeColumn` is c.
  game.edgeColumn = game.edges.map((_, j) => Math.max(game.vertices[j].column, game.vertices[j + 1].column));
  game.columns = game.classes.map(cls => {
    const cut = new Set(cls.cuts);
    let level = 0;
    game.edges.forEach((_, j) => { if (!cut.has(j)) level = Math.max(level, game.edgeColumn[j]); });
    if (!level) return { level, u: 0, v: 0 };
    // The pieces whose right end is at column `level` (the bend when level = m): how many edges
    // they reach to the left, along the top row and along the bottom row.
    let u = 0;
    for (let j = level - 1; j >= 0 && !cut.has(j); j--) u++;
    let v = 0;
    for (let j = level === m ? m : 2 * m - level; j <= 2 * m - 2 && !cut.has(j); j++) v++;
    return { level, u: Math.max(u, v), v: Math.min(u, v) };
  });
  game.bySimple = Array.from({ length: m + 1 }, (_, s) => game.equations.map((eq, k) => [eq, k]).filter(([eq]) => eq.simple === s).map(([, k]) => k));
  return game;
}

// ---------- the hairpin ----------

const GEOMETRY = { dx: 64, dy: 60, r: 12, padX: 30 };

function geometry(game, { labels = false, wide = false } = {}) {
  const dx = wide ? 92 : GEOMETRY.dx;
  const padY = labels ? (wide ? 40 : 32) : 16;
  const top = padY, bottom = padY + GEOMETRY.dy;
  const pos = game.vertices.map(v => ({
    x: GEOMETRY.padX + v.column * dx,
    y: v.row === "top" ? top : v.row === "bottom" ? bottom : (top + bottom) / 2,
  }));
  return { pos, dx, top, bottom, width: GEOMETRY.padX * 2 + game.m * dx + (wide ? 40 : 10), height: bottom + padY };
}

/** The pieces of a cut set (vertex lists along the path); `hole` is a vertex dug out. */
function piecesOf(game, cuts, hole = null) {
  const cut = new Set(cuts);
  const pieceOf = new Array(game.vertices.length).fill(-1);
  const pieces = [];
  game.vertices.forEach((_, v) => {
    if (v === hole) return;
    if (v === 0 || v - 1 === hole || cut.has(v - 1)) pieces.push([]);
    pieces[pieces.length - 1].push(v);
    pieceOf[v] = pieces.length - 1;
  });
  return { pieces, pieceOf };
}

/** The root of a list of vertices: coefficients on α_0, …, α_m and on δ_0, …, δ_m. */
function rootOf(game, verts) {
  const m = game.m, alpha = new Array(m + 1).fill(0), delta = new Array(m + 1).fill(0);
  for (const v of verts) {
    const s = game.vertices[v].simple;
    alpha[s] += 1;
    if (s === m) delta[m] += 2;
    else { delta[s] += 1; delta[s + 1] -= 1; }
  }
  return { alpha, delta };
}

function combTeX(coeffs, symbol) {
  let out = "";
  coeffs.forEach((c, i) => {
    if (!c) return;
    const abs = Math.abs(c);
    out += `${c < 0 ? "-" : out ? "+" : ""}${abs === 1 ? "" : abs}\\${symbol}_{${i}}`;
  });
  return out || "0";
}

/** "l_{1}+l_{2}" → "l₁+l₂", "-" → "−": the linear forms A_e as SVG text. */
const plainForm = tex => tex.replace(/l_\{(\d+)\}/g, (_, k) => `l${sub(k)}`).replace(/-/g, "−");

/** The commons cuts of a cut set: the columns c such that the cut lies between columns c − 1 and c in both rows. */
function commonCuts(game, cut) {
  const m = game.m, out = [];
  if (cut.has(0)) out.push(1);
  for (let c = 2; c <= m; c++) if (cut.has(c - 1) && cut.has(2 * m - c)) out.push(c);
  return out;
}

/**
 * The hairpin as SVG. `cuts` null draws the plain path; otherwise the pieces are coloured and the
 * cut edges dashed. `hole`: a vertex dug out; `mark`: a vertex ringed; `sel`: vertices
 * highlighted (on the plain path); `clickVertices`/`clickEdges`: hit targets; `edgeText`: a label on every edge;
 * `showCommon`: the common cuts as dashed vertical lines.
 */
function hairpinSVG(game, o = {}) {
  const { cuts = null, hole = null, mark = null, labels = false, size = "md", clickVertices = false, clickEdges = false,
    sel = null, edgeText = null, showCommon = false, aria = "" } = o;
  const g = geometry(game, { labels, wide: Boolean(edgeText) });
  const cut = new Set(cuts ?? []);
  const { pieceOf } = piecesOf(game, cuts ?? [], hole);
  const plain = cuts === null;
  const inSel = (set, v) => set && set.has(v);
  let svg = "";
  if (showCommon && !plain) {
    for (const c of commonCuts(game, cut)) {
      const x = GEOMETRY.padX + (c - 0.5) * g.dx;
      const y2 = c === 1 ? g.top + 18 : g.bottom + 18;
      svg += `<line class="tg-common" x1="${x}" y1="${g.top - 18}" x2="${x}" y2="${y2}"/>`;
    }
  }
  game.edges.forEach((edge, j) => {
    if (j === hole || j + 1 === hole) return;
    const a = g.pos[j], b = g.pos[j + 1];
    const both = (set) => inSel(set, j) && inSel(set, j + 1);
    const cls = plain ? (both(sel) ? "tg-edge tg-sel" : "tg-edge tg-plain")
      : cut.has(j) ? "tg-edge tg-cut" : `tg-edge tg-c${pieceOf[j] % 4}`;
    svg += `<line class="${cls}" x1="${a.x}" y1="${a.y}" x2="${b.x}" y2="${b.y}"/>`;
    if (edgeText) {
      const mx = (a.x + b.x) / 2, my = (a.y + b.y) / 2;
      const row = game.vertices[j + 1].row === "bottom" || game.vertices[j].row === "bottom" ? 1 : -1;
      const turn = game.vertices[j].row === "turn" || game.vertices[j + 1].row === "turn";
      const tx = turn ? mx + 10 : mx, ty = turn ? my + row * 16 : my + row * 16;
      svg += `<text class="tg-etext" x="${tx}" y="${ty + (row > 0 ? 6 : 0)}" text-anchor="${turn ? "start" : "middle"}">${escapeHTML(edgeText[j])}</text>`;
    }
    if (clickEdges) svg += `<line class="tg-hit" data-edge="${j}" x1="${a.x}" y1="${a.y}" x2="${b.x}" y2="${b.y}"><title>${escapeHTML(tr(`第 ${j + 1} 条边`, `edge ${j + 1}`))}</title></line>`;
  });
  game.vertices.forEach((vert, v) => {
    const { x, y } = g.pos[v];
    const r = GEOMETRY.r;
    if (v === hole) {
      svg += `<circle class="tg-hole" cx="${x}" cy="${y}" r="${r}"/>`;
    } else {
      const fill = plain ? (inSel(sel, v) ? "tg-v tg-sel" : "tg-v tg-plain") : `tg-v tg-c${pieceOf[v] % 4}`;
      if (vert.long) svg += `<circle class="tg-ring" cx="${x}" cy="${y}" r="${r + 4}"/>`;
      svg += `<circle class="${fill}" cx="${x}" cy="${y}" r="${r}"/>`;
      if (vert.odd) {
        const d = r * 0.62;
        svg += `<path class="tg-cross" d="M${x - d} ${y - d}L${x + d} ${y + d}M${x - d} ${y + d}L${x + d} ${y - d}"/>`;
      }
    }
    if (mark === v) svg += `<circle class="tg-mark" cx="${x}" cy="${y}" r="${r + 7}"/>`;
    if (labels) {
      const ly = vert.row === "top" ? y - r - 9 : vert.row === "bottom" ? y + r + 19 : y + 5;
      const lx = vert.row === "turn" ? x + r + (vert.long ? 9 : 5) : x;
      svg += `<text class="tg-vtext" x="${lx}" y="${ly}" text-anchor="${vert.row === "turn" ? "start" : "middle"}">α${sub(vert.simple)}</text>`;
    }
    if (clickVertices) svg += `<circle class="tg-hit" data-vertex="${v}" cx="${x}" cy="${y}" r="${r + 6}"><title>α${sub(vert.simple)}</title></circle>`;
  });
  return `<svg class="tg-svg tg-${size}" viewBox="0 0 ${g.width} ${g.height}" width="${g.width}" height="${g.height}" role="img" aria-label="${escapeHTML(aria || tr("发卡形的正根图", "The hairpin"))}">${svg}</svg>`;
}

const gammaHTML = (game, id) => `Γ<sub>${game.label(id)}</sub>`;
const gammaTeX = (game, id) => `\\Gamma_{${game.label(id)}}`;
const rootsTeX = list => list.join(",\\ ");

/** The m buttons of a widget. */
function mButtons(m, allowed = MS) {
  return `<span class="tg-mlabel">${math("m")}</span>` + allowed.map(k =>
    `<button type="button" class="tg-btn${k === m ? " on" : ""}" data-m="${k}" aria-pressed="${k === m}">${k}</button>`).join("");
}

// ---------- widgets ----------

const WIDGETS = {
  paths: { init: () => ({ sel: [] }), render: renderPaths, click: clickPaths },
  cutter: { init: (game, opts) => ({ cuts: new Set(opts.chain ? [] : game.edges.map((_, j) => j)), all: false }), render: renderCutter, click: clickCutter },
  classes: { init: () => ({ rep: new Map() }), render: renderClasses, click: clickClasses },
  equations: { init: game => ({ simple: Math.min(1, game.m), eq: game.bySimple[Math.min(1, game.m)][0] }), render: renderEquations, click: clickEquations },
  play: { init: initPlay, render: renderPlay, click: clickPlay, change: changePlay },
};

/** Replaces the lines `{{game:…}}` of the rendered guide by the widgets (filled by `mountThesisGame`). */
export function fillThesisGame(html) {
  return html.replace(/<p>\{\{game:([a-z]+)((?: [a-z]+(?:=\d+)?)*)\}\}<\/p>/g, (_, kind, args) => {
    const opts = Object.fromEntries(args.trim().split(/\s+/).filter(Boolean).map(arg => { const [k, v] = arg.split("="); return [k, v ?? "1"]; }));
    if (!WIDGETS[kind]) return "";
    return `<div class="tg-widget tg-${kind}" data-kind="${kind}" data-opts="${escapeHTML(JSON.stringify(opts))}"><p class="tg-loading">${tr("载入中……", "Loading…")}</p></div>`;
  });
}

// On narrow screens the status line of the game sticks under the top bar, whose height varies.
function measureTopbar() {
  const bar = document.querySelector(".topbar");
  if (bar) document.documentElement.style.setProperty("--tg-sticky-top", `${Math.round(bar.getBoundingClientRect().height)}px`);
}
let measuring = false;

/** Loads the data of every widget of the page and draws it; the widgets handle their own events. */
export function mountThesisGame(root) {
  measureTopbar();
  if (!measuring) { measuring = true; window.addEventListener("resize", measureTopbar); }
  for (const el of root.querySelectorAll(".tg-widget")) {
    const kind = el.dataset.kind;
    const opts = JSON.parse(el.dataset.opts || "{}");
    const widget = { el, kind, opts, m: Number(opts.m ?? 2), game: null, state: null };
    const spec = WIDGETS[kind];
    const draw = () => {
      const scrolls = [...el.querySelectorAll(".tg-scroll")].map(box => box.scrollTop);
      el.innerHTML = spec.render(widget);
      el.querySelectorAll(".tg-scroll").forEach((box, i) => { box.scrollTop = scrolls[i] ?? 0; });
    };
    widget.draw = draw;
    widget.setM = m => loadGame(m).then(game => {
      stopAuto(widget);
      widget.m = m; widget.game = game; widget.state = spec.init(game, opts);
      draw();
    }).catch(() => { el.innerHTML = `<p class="tg-loading">${tr("数据没有载入。", "The data did not load.")}</p>`; });
    el.addEventListener("click", event => {
      const mButton = event.target.closest("button[data-m]");
      if (mButton && el.contains(mButton)) { widget.setM(Number(mButton.dataset.m)); return; }
      if (widget.game) spec.click(widget, event);
    });
    if (spec.change) el.addEventListener("change", event => { if (widget.game) spec.change(widget, event); });
    widget.setM(widget.m);
  }
}

// ----- paths: the root of a sub-path -----

function renderPaths(w) {
  const { game, state } = w;
  const [a, b] = state.sel;
  let sel = null, info = `<p class="tg-hint">${tr("点一个顶点，再点另一个顶点（也可以再点同一个），看它们之间那一段的根。", "Click a vertex, then another one (or the same one again), to see the root of the piece between them.")}</p>`;
  if (a !== undefined) {
    const lo = Math.min(a, b ?? a), hi = Math.max(a, b ?? a);
    const verts = []; for (let v = lo; v <= hi; v++) verts.push(v);
    sel = new Set(verts);
    const { alpha, delta } = rootOf(game, verts);
    const key = delta.join(",");
    // The other sub-paths with the same root.
    const others = [];
    for (let i = 0; i < game.vertices.length; i++) for (let j = i; j < game.vertices.length; j++) {
      if (i === lo && j === hi) continue;
      const vs = []; for (let v = i; v <= j; v++) vs.push(v);
      if (rootOf(game, vs).delta.join(",") === key) others.push(vs);
    }
    const odd = alpha[0] > 0;
    info = `<p>${b === undefined ? tr("再点一个顶点，选出一段。", "Click a second vertex to choose a piece.") + " " : ""}${tr("这一段", "This piece")}${tr("：", ": ")}${math(`${combTeX(alpha, "alpha")}=${combTeX(delta, "delta")}`)}${tr(odd ? "，奇根（含 α₀）。" : "，偶根。", odd ? ", an odd root (it contains α₀)." : ", an even root.")}</p>
      ${others.length ? `<p class="tg-hint">${tr("同一个根在发卡上还有另一个位置：", "The same root has another place on the hairpin:")}</p><div class="tg-reps">${hairpinSVG(game, { size: "sm", sel: new Set(others[0]), aria: tr("同一个根的另一个位置", "The other place of the same root") })}</div>` : `<p class="tg-hint">${tr("这个根在发卡上只出现这一次。", "This root occurs only once on the hairpin.")}</p>`}`;
  }
  return `<div class="tg-bar">${mButtons(w.m)}</div>
    <div class="tg-figure">${hairpinSVG(game, { labels: true, clickVertices: true, sel, aria: tr("发卡：点顶点选一段", "The hairpin: click vertices to choose a piece") })}</div>
    <div class="tg-info" aria-live="polite">${info}</div>`;
}

function clickPaths(w, event) {
  const hit = event.target.closest("[data-vertex]");
  if (!hit) return;
  const v = Number(hit.dataset.vertex);
  const s = w.state.sel;
  w.state.sel = s.length === 1 ? [s[0], v] : [v];
  w.draw();
}

// ----- cutter: cut edges, see the class (and the term of the chain-sum formula) -----

function chainTermTeX(game, cut) {
  const { pieces } = piecesOf(game, [...cut]);
  const coef = game.edges.map((edge, j) => (cut.has(j) ? null : edge.A)).filter(Boolean);
  const coefTeX = coef.length ? coef.map(a => `(${a})`).join("") : "1";
  // The root vectors from the end α_1 of the bottom row to α_0.
  const fs = pieces.slice().reverse().map(p => `f_{${combTeX(rootOf(game, p).alpha, "alpha")}}`).join("\\,");
  return `${coefTeX}\\;${fs}\\,v_\\lambda`;
}

function renderCutter(w) {
  const { game, state, opts } = w;
  const chain = Boolean(opts.chain);
  const cut = state.cuts;
  const { pieces } = piecesOf(game, [...cut]);
  const roots = pieces.map(p => combTeX(rootOf(game, p).alpha, "alpha"));
  const id = game.classOfCut.get(keyOf(cut));
  const cls = game.classes[id];
  const common = commonCuts(game, cut);
  const total = 2 ** game.edges.length;
  const bar = `<div class="tg-bar">${mButtons(w.m)}
      <button type="button" class="tg-btn" data-act="all">${tr("全部切开", "Cut every edge")}</button>
      <button type="button" class="tg-btn" data-act="none">${tr("一刀不切", "Cut nothing")}</button>
      ${chain && game.m <= 3 ? `<button type="button" class="tg-btn${state.all ? " on" : ""}" data-act="list" aria-pressed="${state.all}">${tr(`列出全部 ${total} 项`, `List all ${total} terms`)}</button>` : ""}</div>`;
  const figure = `<div class="tg-figure">${hairpinSVG(game, { cuts: [...cut], labels: true, clickEdges: true, showCommon: !chain, edgeText: chain ? game.edges.map(e => plainForm(e.A)) : null, aria: tr("发卡：点边切开或接上", "The hairpin: click an edge to cut it or join it") })}</div>`;
  let info;
  if (chain) {
    info = `<p class="tg-hint">${tr("点一条边，把它切开或接上。没切的边贡献它的一次式，各段贡献一个根向量：", "Click an edge to cut or join it. Every edge that is not cut contributes its linear form, every piece a root vector:")}</p>
      <div class="tg-term">${renderMathText(`\\[${chainTermTeX(game, cut)}\\]`)}</div>
      <p class="tg-hint">${mt(tr(`这是链和公式的 \\(2^{${2 * game.m - 1}}=${total}\\) 项之一，每种切法一项。全部切开的那一项系数是 1，单项式是单根向量之积。`, `This is one of the \\(2^{${2 * game.m - 1}}=${total}\\) terms of the chain-sum formula, one for every cut set. The term with every edge cut has coefficient 1, and its monomial is the product of the simple root vectors.`))}</p>
      <table class="tg-table"><thead><tr><th>${tr("边", "Edge")}</th><th>${tr("链上的位置", "Position on the chain")}</th><th>${math("A_e")}</th></tr></thead><tbody>${game.edges.map((e, j) => `<tr><td>${j + 1}</td><td>${math(e.point)}</td><td>${math(e.A)}</td></tr>`).join("")}</tbody></table>`;
    if (state.all && game.m <= 3) {
      const terms = [];
      for (let mask = total - 1; mask >= 0; mask--) {
        const set = new Set(game.edges.map((_, j) => j).filter(j => (mask >> j) & 1));
        terms.push(`<li>${math(chainTermTeX(game, set))}</li>`);
      }
      info += `<ol class="tg-terms">${terms.join("")}</ol>`;
    }
  } else {
    info = `<p class="tg-hint">${tr("点一条边，把它切开或接上；虚的竖线是公切口。", "Click an edge to cut or join it; the dashed vertical lines are the common cuts.")}</p>
      <p>${tr("各段的根", "The roots of the pieces")}：${math(rootsTeX(roots))}</p>
      <p>${tr("这是", "This is")} ${gammaHTML(game, id)}${tr("，PBW 单项式 ", ", with PBW monomial ")}${math(`f_{${gammaTeX(game, id)}}=${cls.pbw}`)}${tr("。", ".")}
      ${cls.all_cuts.length > 1 ? tr(`同一类一共 ${cls.all_cuts.length} 种切法（翻转公切块得到）：`, `The class has ${cls.all_cuts.length} cut sets (obtained by flipping common-cut blocks):`) : tr("这一类只有这一种切法。", "This class has this cut set only.")}</p>
      ${cls.all_cuts.length > 1 ? `<div class="tg-reps">${cls.all_cuts.map(c => hairpinSVG(game, { cuts: c, size: "sm", showCommon: true })).join("")}</div>` : ""}
      <p class="tg-hint">${tr(`公切口 ${common.length} 个，把图分成 ${common.length + 1} 块。切法一共 ${total} 种，分成 ${game.classes.length} 类。`, `${common.length} common cut${common.length === 1 ? "" : "s"}, so ${common.length + 1} block${common.length ? "s" : ""}. There are ${total} cut sets in ${game.classes.length} classes.`)}</p>`;
  }
  return `${bar}${figure}<div class="tg-info" aria-live="polite">${info}</div>`;
}

function clickCutter(w, event) {
  const act = event.target.closest("button[data-act]")?.dataset.act;
  const edges = w.game.edges.map((_, j) => j);
  if (act === "all") w.state.cuts = new Set(edges);
  else if (act === "none") w.state.cuts = new Set();
  else if (act === "list") w.state.all = !w.state.all;
  else {
    const hit = event.target.closest("[data-edge]");
    if (!hit) return;
    const j = Number(hit.dataset.edge);
    if (w.state.cuts.has(j)) w.state.cuts.delete(j); else w.state.cuts.add(j);
  }
  w.draw();
}

// ----- classes: the PBW basis -----

const cardCache = new Map();
function classCard(game, cls, rep = 0, options = {}) {
  const key = `${game.m}:${cls.id}:${rep % cls.all_cuts.length}:${options.flip ? 1 : 0}:${options.extra ?? ""}:${document.documentElement.lang}`;
  if (!cardCache.has(key)) cardCache.set(key, classCardHTML(game, cls, rep, options));
  return cardCache.get(key);
}
function classCardHTML(game, cls, rep, { flip = false, extra = "" }) {
  const cuts = cls.all_cuts[rep % cls.all_cuts.length];
  return `<figure class="tg-card" data-class="${cls.id}">
      ${hairpinSVG(game, { cuts, size: "sm", showCommon: flip })}
      <figcaption><b>${gammaHTML(game, cls.id)}</b>${extra}
        ${flip && cls.all_cuts.length > 1 ? `<button type="button" class="tg-btn tg-flip" data-flip="${cls.id}" title="${escapeHTML(tr("翻转公切块", "Flip a common-cut block"))}">⇅ ${rep % cls.all_cuts.length + 1}/${cls.all_cuts.length}</button>` : ""}
        <span class="tg-roots">${math(rootsTeX(cls.roots_alpha))}</span>
        ${flip ? `<span class="tg-pbw">${math(cls.pbw)}</span>` : ""}</figcaption>
    </figure>`;
}

function renderClasses(w) {
  const { game, state } = w;
  const total = 2 ** game.edges.length;
  return `<div class="tg-bar">${mButtons(w.m)}</div>
    <p class="tg-hint">${mt(tr(`\\(m=${game.m}\\)：${total} 种切法，${game.classes.length} 类，所以权空间 \\(U(\\mathfrak n^-)_{-\\beta}\\) 是 ${game.classes.length} 维。有不止一种切法的类可以点 ⇅ 翻转。`, `\\(m=${game.m}\\): ${total} cut sets in ${game.classes.length} classes, so the weight space \\(U(\\mathfrak n^-)_{-\\beta}\\) has dimension ${game.classes.length}. Classes with more than one cut set can be flipped with ⇅.`))}</p>
    <div class="tg-cards">${game.order.map(id => classCard(game, game.classes[id], state.rep.get(id) ?? 0, { flip: true })).join("")}</div>`;
}

function clickClasses(w, event) {
  const flip = event.target.closest("[data-flip]");
  if (!flip) return;
  const id = Number(flip.dataset.flip);
  w.state.rep.set(id, (w.state.rep.get(id) ?? 0) + 1);
  w.draw();
}

// ----- equations -----

/** The representative of a class closest to the picture of Γ_0 (α back in the hole, on its own). */
function nearest(game, id, target) {
  let best = null, bestDistance = Infinity;
  for (const cuts of game.classes[id].all_cuts) {
    const set = new Set(cuts);
    let d = 0;
    game.edges.forEach((_, j) => { if (set.has(j) !== target.has(j)) d += 1; });
    if (d < bestDistance) { best = cuts; bestDistance = d; }
  }
  return best;
}

function g0Cuts(game, eq) {
  return new Set([...eq.cuts, eq.hole - 1, eq.hole].filter(j => j >= 0 && j < game.edges.length));
}

function termTeX(coef, variable, first) {
  const c = String(coef).trim();
  if (c === "1") return `${first ? "" : "+"}${variable}`;
  if (c === "-1") return `-${variable}`;
  if (/^-?\d+$/.test(c)) return `${first || c.startsWith("-") ? "" : "+"}${c}\\,${variable}`;
  return `${first ? "" : "+"}(${c})\\,${variable}`;
}

function equationTeX(game, eq) {
  const ids = [eq.G0, ...eq.others];
  return ids.map((id, k) => termTeX(eq.coefficients[id], `t_{${gammaTeX(game, id)}}`, k === 0)).join("") + "=0";
}

function equationDetail(game, eq, known = null) {
  const target = g0Cuts(game, eq);
  const card = (id, role) => {
    const status = known ? (known.has(id) ? ` <span class="tg-known-tag">${tr("已知", "known")}</span>` : ` <span class="tg-unknown-tag">${tr("未知", "unknown")}</span>`) : "";
    return `<figure class="tg-card${known?.has(id) ? " known" : ""}">
      ${hairpinSVG(game, { cuts: id === eq.G0 ? [...target] : nearest(game, id, target), mark: eq.hole, size: "sm" })}
      <figcaption><b>${gammaHTML(game, id)}</b>${status}<span class="tg-role">${role}</span>
        <span class="tg-coef">${tr("系数", "coefficient")} ${math(eq.coefficients[id])}</span></figcaption></figure>`;
  };
  return `<div class="tg-eqhead">
      <figure class="tg-card tg-holecard">${hairpinSVG(game, { cuts: eq.cuts, hole: eq.hole, labels: true, size: "md" })}
        <figcaption>${tr("洞图", "Hole graph")} ${math("\\Gamma'")}${tr("：在 ", ": ")}${math(`\\alpha_{${eq.simple}}`)}${tr(" 处挖洞，其余是 ", " dug out; the rest is the partition ")}${math(`\\{${rootsTeX(eq.roots)}\\}`)}${tr(" 这个 ", " of ")}${math(`\\beta-\\alpha_{${eq.simple}}`)}${tr(" 的划分", "")}</figcaption></figure>
      <div class="tg-eqtex">${renderMathText(`\\[${equationTeX(game, eq)}\\]`)}</div></div>
    <div class="tg-cards">${card(eq.G0, tr("α 放回洞里，自成一段：系数依赖 λ", "α back in the hole on its own: the coefficient depends on λ"))}${eq.others.map(id => card(id, tr("α 接到邻段上：系数是非零常数", "α joined to a neighbour: a non-zero constant"))).join("")}</div>`;
}

function renderEquations(w) {
  const { game, state } = w;
  const eq = game.equations[state.eq];
  const tabs = game.bySimple.map((list, s) => `<button type="button" class="tg-btn${s === state.simple ? " on" : ""}" data-simple="${s}" aria-pressed="${s === state.simple}">α${sub(s)} <small>(${list.length})</small></button>`).join("");
  const list = game.bySimple[state.simple].map(k => {
    const e = game.equations[k];
    return `<button type="button" class="tg-eqbtn${k === state.eq ? " on" : ""}" data-eq="${k}" aria-pressed="${k === state.eq}">${hairpinSVG(game, { cuts: e.cuts, hole: e.hole, size: "xs" })}</button>`;
  }).join("");
  return `<div class="tg-bar">${mButtons(w.m)}</div>
    <div class="tg-bar">${tr("单根", "Simple root")}：${tabs}</div>
    <div class="tg-bar tg-eqlist">${list}</div>
    <div class="tg-info">${equationDetail(game, eq)}</div>`;
}

function clickEquations(w, event) {
  const simple = event.target.closest("[data-simple]");
  const eqButton = event.target.closest("[data-eq]");
  if (simple) { w.state.simple = Number(simple.dataset.simple); w.state.eq = w.game.bySimple[w.state.simple][0]; }
  else if (eqButton) w.state.eq = Number(eqButton.dataset.eq);
  else return;
  w.draw();
}

// ----- play -----

function initPlay(game, opts) {
  return { known: new Set([game.init]), log: [], selected: null, message: null, rounds: 0, pureRounds: true,
    noA0: false, noAm: false, hints: false, columns: Boolean(opts.columns), fresh: null };
}

const enabled = (w, eq) => !(w.state.noA0 && eq.simple === 0) && !(w.state.noAm && eq.simple === w.game.m);

/** What an equation gives now: { ok, deduces } or { ok: false, reason }. */
function judge(w, k) {
  const { game, state } = w;
  const eq = game.equations[k];
  if (!enabled(w, eq)) return { ok: false, reason: tr("这个单根的方程已经关掉了。", "The equations of this simple root are switched off.") };
  if (!state.known.has(eq.G0)) return { ok: false, reason: tr(`${gammaHTML(game, eq.G0)}（α 自成一段的那一个）还不知道。规则要求它已知：它的系数是 λ 的一次式，在某些 λ 处为零，不能拿这个方程去解它。`, `${gammaHTML(game, eq.G0)} (the one with α on its own) is not known yet. The rule needs it known: its coefficient is linear in λ and vanishes at some λ, so the equation cannot be used to solve for it.`) };
  const unknown = eq.others.filter(id => !state.known.has(id));
  if (!unknown.length) return { ok: false, reason: tr("这个方程里的未知数都已经知道了，推不出新的。", "Every unknown of this equation is known already; it gives nothing new.") };
  if (unknown.length > 1) return { ok: false, reason: tr(`接上的那几个里有 ${unknown.length} 个未知（${unknown.map(id => gammaHTML(game, id)).join("、")}），一个方程解不出两个。`, `${unknown.length} of the joined ones are unknown (${unknown.map(id => gammaHTML(game, id)).join(", ")}); one equation cannot give two of them.`) };
  return { ok: true, deduces: unknown[0] };
}

const usable = w => w.game.equations.map((_, k) => k).filter(k => judge(w, k).ok);

function sortKey(game, id) {
  const c = game.columns[id];
  return [c.level, c.v, c.u, id];
}
const compare = (a, b) => { for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return a[i] - b[i]; return 0; };

/** The next step: column by column (Lemma 5.2), or along the winning play of the data. */
function nextStep(w) {
  const { game, state } = w;
  const ok = usable(w);
  if (!ok.length) return null;
  if (state.columns) return ok.reduce((best, k) => (best === null || compare(sortKey(game, judge(w, k).deduces), sortKey(game, judge(w, best).deduces)) < 0 ? k : best), null);
  for (const step of game.play.rounds.flat()) if (ok.includes(step.equation)) return step.equation;
  return ok[0];
}

function apply(w, k, { round = false } = {}) {
  const verdict = judge(w, k);
  const { game, state } = w;
  state.selected = k;
  if (!verdict.ok) { state.message = { ok: false, text: verdict.reason }; return false; }
  state.known.add(verdict.deduces);
  state.fresh = verdict.deduces;
  if (!round) state.pureRounds = false;
  const eq = game.equations[k];
  state.log.push({ k, deduces: verdict.deduces });
  state.message = { ok: true, text: tr(`用 α${sub(eq.simple)} 的这个方程解出 ${gammaHTML(game, verdict.deduces)}。`, `This equation of α${sub(eq.simple)} gives ${gammaHTML(game, verdict.deduces)}.`) };
  return true;
}

function playRound(w) {
  const { state } = w;
  const ok = usable(w);
  if (!ok.length) return false;
  const seen = new Set();
  for (const k of ok) {
    const d = judge(w, k).deduces;
    if (d === undefined || seen.has(d)) continue;
    seen.add(d);
    apply(w, k, { round: true });
  }
  state.rounds += 1;
  state.message = { ok: true, text: tr(`第 ${state.rounds} 轮：同时推出 ${seen.size} 个。`, `Round ${state.rounds}: ${seen.size} found at once.`) };
  return true;
}

function stopAuto(w) {
  if (w.timer) { clearInterval(w.timer); w.timer = null; }
}

function statusLine(w) {
  const { game, state } = w;
  const N = game.classes.length, k = state.known.size;
  let text = tr(`已知 ${k} / ${N}`, `Known: ${k} / ${N}`);
  if (state.rounds && state.pureRounds) text += tr(`，走了 ${state.rounds} 轮`, `, after ${state.rounds} round${state.rounds === 1 ? "" : "s"}`);
  if (k === N) return `<p class="tg-status won">${text}${mt(tr("。全部已知：每个 \\(t_\\Gamma\\) 都由 \\(t_{\\Gamma_{\\rm init}}\\) 决定，所以奇异向量至多一维。", ". All known: every \\(t_\\Gamma\\) is determined by \\(t_{\\Gamma_{\\rm init}}\\), so the singular vectors form at most a line."))}</p>`;
  if (!usable(w).length) return `<p class="tg-status stuck">${text}${tr("。没有能用的方程了，推不下去。", ". No equation can be used any more: the game is stuck.")}</p>`;
  return `<p class="tg-status">${text}</p>`;
}

function classesHTML(w) {
  const { game, state } = w;
  const card = id => {
    const c = game.columns[id];
    const extra = state.columns && c.level ? ` <span class="tg-uv">(${c.u}, ${c.v})</span>` : "";
    return classCard(game, game.classes[id], 0, { extra }).replace('class="tg-card"', `class="tg-card${state.known.has(id) ? " known" : ""}${state.fresh === id ? " fresh" : ""}${id === game.init ? " init" : ""}"`);
  };
  if (!state.columns) return `<div class="tg-cards">${game.order.map(card).join("")}</div>`;
  const groups = [];
  for (let level = 0; level <= game.m; level++) {
    const ids = game.classes.map(cls => cls.id).filter(id => game.columns[id].level === level).sort((a, b) => compare(sortKey(game, a), sortKey(game, b)));
    const head = level === 0 ? tr("全部切开", "Everything cut")
      : tr(`第 ${level} 列向左接上（第 ${level} 列以右全切）：${ids.length} 类`, `Column ${level} joined to the left (everything cut to the right of column ${level}): ${ids.length} class${ids.length === 1 ? "" : "es"}`);
    groups.push(`<div class="tg-group"><h5>${head}</h5><div class="tg-cards">${ids.map(card).join("")}</div></div>`);
  }
  return groups.join("");
}

const rowCache = new Map();
const holeSVG = (game, k) => {
  const key = `${game.m}:${k}`;
  if (!rowCache.has(key)) rowCache.set(key, hairpinSVG(game, { cuts: game.equations[k].cuts, hole: game.equations[k].hole, size: "xs", aria: tr("洞图", "Hole graph") }));
  return rowCache.get(key);
};
function equationsHTML(w) {
  const { game, state } = w;
  const hint = new Set(state.hints ? usable(w) : []);
  const used = new Set(state.log.map(step => step.k));
  return game.bySimple.map((list, s) => `<div class="tg-eqgroup${!enabled(w, { simple: s }) ? " off" : ""}"><h5>α${sub(s)}${tr(" 的方程", "")} <small>(${list.length})</small></h5>
      <div class="tg-eqrows">${list.map(k => {
        const eq = game.equations[k];
        const lab = id => `<span class="${state.known.has(id) ? "k" : "u"}">${gammaHTML(game, id)}</span>`;
        return `<button type="button" class="tg-eqrow${hint.has(k) ? " hint" : ""}${used.has(k) ? " used" : ""}${state.selected === k ? " on" : ""}" data-eq="${k}">
          ${holeSVG(game, k)}
          <span class="tg-eqtext">${lab(eq.G0)} → ${eq.others.map(lab).join(" ")}</span></button>`;
      }).join("")}</div></div>`).join("");
}

function renderPlay(w) {
  const { game, state } = w;
  const m = game.m;
  const message = state.message ? `<p class="tg-msg ${state.message.ok ? "ok" : "no"}">${state.message.text}</p>` : `<p class="tg-msg">${tr("点右边（窄屏时在下面）的一个方程试试。每个方程写成“α 自成一段的那一类 → 接上邻段的那几类”；绿色的已知。", "Click one of the equations (on the right, or below on a narrow screen). Each is written “the class with α on its own → the classes with α joined”; the green ones are known.")}</p>`;
  const detail = state.selected !== null ? `<details class="tg-detail" open><summary>${tr("这个方程", "This equation")}</summary>${equationDetail(game, game.equations[state.selected], state.known)}</details>` : "";
  const log = state.log.length ? `<details class="tg-logbox"><summary>${tr(`走过的 ${state.log.length} 步`, `The ${state.log.length} steps so far`)}</summary><ol class="tg-log">${state.log.map(step => `<li>α${sub(game.equations[step.k].simple)}：${gammaHTML(game, step.deduces)}</li>`).join("")}</ol></details>` : "";
  return `<div class="tg-bar">${mButtons(w.m)}
      <button type="button" class="tg-btn" data-act="step">${tr("下一步", "Next step")}</button>
      <button type="button" class="tg-btn" data-act="round">${tr("走一轮", "One round")}</button>
      <button type="button" class="tg-btn${w.timer ? " on" : ""}" data-act="auto">${w.timer ? tr("停下", "Stop") : tr("自动走完", "Play to the end")}</button>
      <button type="button" class="tg-btn" data-act="reset">${tr("重置", "Reset")}</button></div>
    <div class="tg-bar tg-options">
      <label><input type="checkbox" data-opt="noA0"${state.noA0 ? " checked" : ""}> ${tr("不用", "without the equations of")} α₀${tr(" 的方程", "")}</label>
      <label><input type="checkbox" data-opt="noAm"${state.noAm ? " checked" : ""}> ${tr("不用", "without the equations of")} α${sub(m)}${tr(" 的方程", "")}</label>
      <label><input type="checkbox" data-opt="hints"${state.hints ? " checked" : ""}> ${tr("标出现在能用的方程", "mark the equations that can be used now")}</label>
      <label><input type="checkbox" data-opt="columns"${state.columns ? " checked" : ""}> ${tr("按列排、按列走（逐列推进的引理）", "arrange and play column by column (the lemma)")}</label></div>
    <div class="tg-live" aria-live="polite">${statusLine(w)}${message}</div>
    <div class="tg-board"><div class="tg-board-classes tg-scroll">${classesHTML(w)}</div><div class="tg-board-eqs tg-scroll">${equationsHTML(w)}</div></div>
    ${detail}${log}`;
}

function clickPlay(w, event) {
  const { state } = w;
  const act = event.target.closest("button[data-act]")?.dataset.act;
  const eqButton = event.target.closest("[data-eq]");
  if (act === "reset") { stopAuto(w); w.state = initPlay(w.game, { columns: state.columns }); Object.assign(w.state, { noA0: state.noA0, noAm: state.noAm, hints: state.hints }); }
  else if (act === "step") {
    stopAuto(w);
    const k = nextStep(w);
    if (k !== null) apply(w, k);
    else state.message = { ok: false, text: state.known.size === w.game.classes.length ? tr("已经全部推出来了。", "Everything is found already.") : tr("没有能用的方程了。", "No equation can be used.") };
  }
  else if (act === "round") { stopAuto(w); playRound(w); }
  else if (act === "auto") {
    if (w.timer) stopAuto(w);
    else {
      const delay = w.game.classes.length <= 7 ? 600 : w.game.classes.length <= 25 ? 300 : 110;
      w.timer = setInterval(() => {
        if (!document.contains(w.el)) { stopAuto(w); return; }
        const k = nextStep(w);
        if (k === null) { stopAuto(w); w.draw(); return; }
        apply(w, k);
        w.draw();
      }, delay);
    }
  } else if (eqButton) { stopAuto(w); apply(w, Number(eqButton.dataset.eq)); }
  else return;
  w.draw();
}

function changePlay(w, event) {
  const opt = event.target.dataset?.opt;
  if (!opt) return;
  w.state[opt] = event.target.checked;
  w.draw();
}

