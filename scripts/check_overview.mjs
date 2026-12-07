#!/usr/bin/env node
// Validator for the guides content/overview/*.md and their English versions content/en/overview/*.md.
// Usage: node scripts/check_overview.mjs
// Renders each page with the site's own renderer and checks structure, formulas, links, wording,
// citation spelling and the numbering of the paper (arXiv:1903.04683v1). Exit code 1 on any error.
import fs from "node:fs";
import path from "node:path";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";
import { renderMarkdown } from "../src/markdown.js";

const siteDir = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const require = createRequire(path.join(siteDir, "package.json"));
const yaml = require("js-yaml");
const katex = require("katex");

const registry = yaml.load(fs.readFileSync(path.join(siteDir, "content", "registry.yaml"), "utf8"));
const byId = new Map(registry.concepts.map((c) => [c.id, c]));
const computations = new Set((yaml.load(fs.readFileSync(path.join(siteDir, "content", "computations.yaml"), "utf8")).computations ?? []).map(entry => entry.id));
const experimentIds = new Set(JSON.parse(fs.readFileSync(path.join(siteDir, "content", "sage", "experiments", "index.json"), "utf8")).map(entry => entry.id));
const caseIds = new Set(JSON.parse(fs.readFileSync(path.join(siteDir, "content", "sage", "cases", "index.json"), "utf8")).map(entry => entry.id));
const ROUTES = ["c", "book", "lean", "paper", "papers", "paper-guide", "lean-reading", "errata", "computations", "classification", "borels", "thesis-game", "worked", "experiments", "exp", "cases", "case", "list", "results", "graph"];

// Required H2 headings (a heading counts when it contains the text), Chinese and English.
const PAGES = {
  "paper.md": {
    zh: ["论文证明了什么", "记号与约定", "主公式", "证明的结构", "其他 basic 型", "用到的外部结果", "编号条目一览", "阅读顺序"],
    en: ["What the paper proves", "Notation", "The main formula", "How the proofs go", "Other basic types", "External results", "The numbered items", "Reading order"],
  },
  "lean-reading.md": {
    zh: ["主命题", "位置记号与论文记号", "逐项对照", "一个算例", "其余五个陈述", "通用的读法", "需要人来读和信任的部分"],
    en: ["The main statement", "Positions and the paper's indices", "Term by term", "A worked example", "The other five statements", "How to read", "What a human has to read and trust"],
  },
  "errata.md": {
    zh: ["一览", "支配权的定义", "Corollary 3", "Lemma 4", "Theorem 5", "Frobenius", "Conjecture 8", "gl(2m|2n)", "根向量表", "Example 10", "拼写", "核对过"],
    en: ["Overview", "dominant weights", "Corollary 3", "Lemma 4", "Theorem 5", "Frobenius", "Conjecture 8", "gl(2m|2n)", "root vectors", "Example 10", "Spelling", "Checked"],
  },
  "computations.md": {
    zh: ["计算引擎", "验证公式", "猜", "Lean 陈述的数值检验", "Kac 模", "osp 型", "符号判据", "还没有算的"],
    en: ["The engine", "Checking the formula", "Guessing", "testing the Lean statements", "Kac modules", "osp", "symbol criterion", "Not computed yet"],
  },
  "experiments.md": {
    zh: ["数据从哪里来", "怎么复现", "方法", "怎么读结果"],
    en: ["Where the data come from", "Reproducing", "Method", "Reading the results"],
  },
  "classification.md": {
    zh: ["问题", "定理", "猜想", "四种状态", "逐格的现状", "怎么读这张表", "出处"],
    en: ["The question", "Theorem", "Conjecture", "The four states", "Cell by cell", "How to read the table", "Sources"],
  },
  "borels.md": {
    zh: ["设定", "定理", "例子", "证明的思路", "支撑", "奇反射", "不成立", "osp 的计算", "F(4)", "sl(n|n)", "覆盖表", "现在的问题", "出处"],
    en: ["The setting", "The theorem", "An example", "How the proof goes", "support", "odd reflections", "fails", "osp", "F(4)", "sl(n|n)", "coverage table", "The question now", "Sources"],
  },
  "thesis-game.md": {
    zh: ["问题与设定", "发卡图", "划分图与 PBW 基", "挖洞方程", "游戏", "为什么总能赢", "与本站结果的关系", "计算核对", "没有形式化的", "出处"],
    en: ["The setting", "The hairpin", "Partitions and the PBW basis", "Digging a hole", "The game", "Why the game is always won", "Relation to the results of this site", "Computed checks", "Not formalized", "Sources"],
  },
  "worked.md": {
    zh: ["两边怎么算", "一致", "复现", "没有做的"],
    en: ["How the two sides are computed", "agree", "Reproducing", "Not done"],
  },
  "cases.md": {
    zh: ["记号", "三条结论", "读系数"],
    en: ["Notation", "The three statements", "Reading the coefficients"],
  },
};

const FORBIDDEN = [/学习路径/, /学习路线/, /已掌握/, /掌握程度/, /闯关/, /关卡/, /解锁/, /打卡/, /新手/];
const PLACEHOLDERS = [/TODO/i, /TBD/, /FIXME/, /XXX/, /待补/, /待定/, /占位/, /\(\?\?\)/, /SITE(MATH|CODE)\d+TOKEN/];
const BAD_CITES = [
  [/Liu-Luo-Wang|Cheng-Wang|Mickelsson-Zhelobenko|Kazhdan-Lusztig/, "use an en dash in author names"],
];

// The numbered items of arXiv:1903.04683v1 (one shared counter): Theorem 1, Example 2, Corollary 3,
// Lemma 4, Theorem 5, Remark 6, Remark 7, Conjecture 8, Proposition 9, Example 10; equations
// (1)–(15); sections §1, §2, §2.1–§2.4.
const LLW_LABELS = new Set(["theorem 1", "example 2", "corollary 3", "lemma 4", "theorem 5", "remark 6", "remark 7",
  "conjecture 8", "proposition 9", "example 10"]);
const LLW_SECTIONS = new Set(["1", "2", "2.1", "2.2", "2.3", "2.4"]);
// Labels of other works that the guides may cite (each checked against its source).
const EXTERNAL = {
  "Serganova 1996": ["theorem 5.5", "lemma 5.4"],
  "Musson 2017": ["theorem 9.1", "theorem 9.2"],
  // Explicit Šapovalov elements in type A (arXiv:2203.02813): arbitrary Borel (3.7), gl(m) (2.3), distinguished (2.6).
  "Musson 2022": ["theorem 3.7", "theorem 2.3", "theorem 2.6"],
  "Cheng–Wang 2017": ["lemma 2.3"],
  // Odd Verma's theorem (arXiv:2502.14274): the submodule generated by f_α v (3.24), two branches do not meet (5.14).
  "Hirota 2025": ["proposition 3.24", "lemma 5.14"],
  // arXiv:2607.29155, §4.9: Hom of dimension two for psl(2|2).
  "Musson 2026": [],
};
const KIND_RE = /\b(Theorems?|Lemmas?|Propositions?|Corollar(?:y|ies)|Remarks?|Examples?|Definitions?|Conjectures?)\s+(\d+(?:\.\d+)*(?:\s*[–、,]\s*\d+(?:\.\d+)*)*)/g;
const singular = (k) => k.toLowerCase().replace(/ies$/, "y").replace(/s$/, "");

/** The citation in force at position i: the nearest external prefix in the same sentence. */
function citeContext(text, i) {
  let win = text.slice(Math.max(0, i - 60), i);
  const cut = Math.max(win.lastIndexOf("。"), win.lastIndexOf("；"), win.lastIndexOf(". "), win.lastIndexOf("\n"), win.lastIndexOf("（"), win.lastIndexOf("("));
  if (cut >= 0) win = win.slice(cut + 1);
  let best = null, bestPos = -1;
  for (const prefix of Object.keys(EXTERNAL)) {
    const pos = win.lastIndexOf(prefix);
    if (pos > bestPos) { best = prefix; bestPos = pos; }
  }
  return best;
}

const mathPattern = /\\\[([\s\S]*?)\\\]|\\\(([\s\S]*?)\\\)/g;
const wikiPattern = /\[\[([^\]|]+)(?:\|([^\]]+))?\]\]/g;

let totalErrors = 0;
for (const [file, headings] of Object.entries(PAGES)) {
  for (const [language, dir] of [["zh", path.join(siteDir, "content", "overview")], ["en", path.join(siteDir, "content", "en", "overview")]]) {
    const full = path.join(dir, file);
    const name = `${language === "en" ? "en/" : ""}${file}`;
    if (!fs.existsSync(full)) {
      if (language === "zh") { console.log(`${name}: missing`); totalErrors += 1; }
      else console.log(`${name}: no English version (the Chinese text is shown)`);
      continue;
    }
    const errors = [];
    const src = fs.readFileSync(full, "utf8");

    // Structure.
    if (/^---\s*$/.test(src.split("\n")[0])) errors.push("front matter");
    if (/^# /m.test(src)) errors.push("H1 heading present");
    if (/^#/.test(src)) errors.push("must start with an intro paragraph, not a heading");
    const h2 = [...src.matchAll(/^## (.+)$/gm)].map((m) => m[1].trim());
    for (const h of headings[language]) if (!h2.some((x) => x.includes(h))) errors.push(`missing H2 containing “${h}”`);
    for (const h of h2) if (/\\\(|\\\[|\$/.test(h)) errors.push(`math in H2 “${h}” renders badly in the page TOC`);

    // Math delimiters and KaTeX.
    const count = (re) => (src.match(re) || []).length;
    if (count(/\\\(/g) !== count(/\\\)/g)) errors.push("unbalanced \\( \\)");
    if (count(/\\\[/g) !== count(/\\\]/g)) errors.push("unbalanced \\[ \\]");
    const codeless = src.replace(/```[\s\S]*?```/g, "").replace(/`[^`\n]*`/g, "");
    const prose = codeless.replace(mathPattern, "M");
    if (prose.includes("$")) errors.push("contains $ outside formulas");
    for (const m of src.matchAll(mathPattern)) {
      const tex = (m[1] ?? m[2]).trim();
      try {
        katex.renderToString(tex, { displayMode: m[1] !== undefined, throwOnError: true, strict: "ignore" });
      } catch (e) {
        errors.push(`KaTeX error in “${tex.slice(0, 70)}”: ${e.message.split("\n")[0]}`);
      }
    }
    // A display formula inside a list item ends the list in this renderer.
    let blockIsList = false;
    for (const line of src.split("\n")) {
      if (!line.trim()) { blockIsList = false; continue; }
      if (/^\s*(?:[-*]|\d+\.)\s/.test(line)) blockIsList = true;
      if (/^\s*\\\[/.test(line) && blockIsList) errors.push(`display formula inside a list item: “${line.trim().slice(0, 40)}”`);
    }

    // Links: concepts, computations, site routes.
    const links = [...codeless.matchAll(wikiPattern)].map((m) => m[1].trim());
    const unknown = [...new Set(links.filter((id) => !byId.has(id)))];
    if (unknown.length) errors.push(`unknown concept ids: ${unknown.join(", ")}`);
    for (const m of codeless.matchAll(wikiPattern)) {
      const title = byId.get(m[1].trim())?.title ?? "";
      if (!m[2] && /[_^{}]/.test(title)) errors.push(`[[${m[1]}]] would show the raw title “${title}”; give display text`);
    }
    for (const [, id] of codeless.matchAll(/#\/computations\?at=([a-z0-9-]+)/g)) if (!computations.has(id)) errors.push(`link to unknown computation ${id}`);
    for (const [, route] of codeless.matchAll(/\]\(#\/([a-z-]+)/g))
      if (!ROUTES.includes(route)) errors.push(`link to unknown route #/${route}`);
    for (const [, id] of codeless.matchAll(/\]\(#\/exp\/([a-z0-9-]+)\)/g)) if (!experimentIds.has(id)) errors.push(`link to unknown experiment ${id}`);
    for (const [, id] of codeless.matchAll(/\]\(#\/case\/([a-z0-9-]+)\)/g)) if (!caseIds.has(id)) errors.push(`link to unknown case ${id}`);

    // Render with the site renderer.
    const { html } = renderMarkdown(src, (id) => byId.get(id));
    if (html.includes("katex-error")) errors.push("rendered HTML contains katex-error");
    if (/SITE(MATH|CODE)\d+TOKEN/.test(html)) errors.push("unreplaced placeholder token in HTML");
    if (/class="wiki missing"/.test(html)) errors.push("rendered HTML contains a missing wiki link");
    if (/\[\[|\]\]/.test(html.replace(/<[^>]+>/g, ""))) errors.push("leftover [[ ]] in rendered text");

    // Wording, placeholders, citation spelling (prose only: formulas and code removed).
    for (const re of FORBIDDEN) if (re.test(prose)) errors.push(`forbidden wording ${re}`);
    for (const re of PLACEHOLDERS) if (re.test(prose.replace(/~~[\s\S]*?~~/g, ""))) errors.push(`placeholder token ${re}`);
    for (const [re, why] of BAD_CITES) if (re.test(prose)) errors.push(`citation spelling ${re}: ${why}`);
    if (language === "en" && /[一-鿿]/.test(prose)) errors.push("Chinese characters in the English version");

    // Numbered items and sections of the paper.
    for (const m of prose.matchAll(KIND_RE)) {
      const kind = singular(m[1]);
      const external = citeContext(prose, m.index);
      for (const n of m[2].split(/\s*[–、,]\s*/)) {
        const key = `${kind} ${n.toLowerCase()}`;
        if (external) { if (!EXTERNAL[external].includes(key)) errors.push(`unchecked label “${external} ${m[1]} ${n}”`); }
        else if (!LLW_LABELS.has(key)) errors.push(`not a label of the paper: “${m[1]} ${n}”`);
      }
    }
    for (const m of prose.matchAll(/§\s*(\d+(?:\.\d+)*)/g)) if (!LLW_SECTIONS.has(m[1]) && !citeContext(prose, m.index)) errors.push(`not a section of the paper: §${m[1]}`);
    for (const m of prose.matchAll(/(?:式|公式|[Ee]q\.|[Ff]ormulas?|[Ee]quations?)\s*\((\d+)\)/g)) if (Number(m[1]) < 1 || Number(m[1]) > 15) errors.push(`equation (${m[1]}) is not an equation of the paper`);

    const han = (prose.match(/\p{Script=Han}/gu) || []).length;
    console.log(`${name}: ${h2.length} sections, ${links.length} concept links, ${language === "zh" ? `${han} Han chars, ` : ""}${errors.length} errors`);
    for (const e of errors) console.log(`  error: ${e}`);
    totalErrors += errors.length;
  }
}
console.log(totalErrors ? `FAIL (${totalErrors} errors)` : "OK (0 errors)");
process.exit(totalErrors ? 1 : 0);
