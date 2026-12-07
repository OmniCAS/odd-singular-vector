import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import yaml from "js-yaml";
import katex from "katex";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const contentDir = path.join(root, "content");
const conceptDir = path.join(contentDir, "concepts");

const args = process.argv.slice(2);
const allowMissing = args.includes("--allow-missing");
const onlyArg = args.find((a) => a.startsWith("--only="));
const only = onlyArg ? new Set(onlyArg.slice(7).split(",").filter(Boolean)) : null;

const errors = [];
const warnings = [];
const err = (m) => errors.push(m);
const warn = (m) => warnings.push(m);

const registry = yaml.load(fs.readFileSync(path.join(contentDir, "registry.yaml"), "utf8"));
const concepts = registry.concepts;
const byId = new Map();
for (const c of concepts) {
  if (byId.has(c.id)) err(`duplicate id ${c.id}`);
  byId.set(c.id, c);
}
const layerIds = new Set(registry.layers.map((l) => l.id));
const layerOrder = new Map(registry.layers.map((l, i) => [l.id, i]));

for (const c of concepts) {
  for (const f of ["id", "title", "en", "layer", "kind", "summary"]) {
    if (!c[f] || typeof c[f] !== "string") err(`${c.id}: missing field ${f}`);
  }
  if (!/^[a-z0-9]+(-[a-z0-9]+)*$/.test(c.id)) err(`${c.id}: id must be kebab-case`);
  if (!layerIds.has(c.layer)) err(`${c.id}: unknown layer ${c.layer}`);
  if (!registry.kinds[c.kind]) err(`${c.id}: unknown kind ${c.kind}`);
  if (c.status && !registry.statuses[c.status]) err(`${c.id}: unknown status ${c.status}`);
  if (!Array.isArray(c.deps)) err(`${c.id}: deps must be a list`);
  if (!Array.isArray(c.sources) || c.sources.length === 0) err(`${c.id}: sources must be a non-empty list`);
  for (const d of c.deps || []) {
    if (!byId.has(d)) err(`${c.id}: unknown dep ${d}`);
    else if (layerOrder.get(byId.get(d).layer) > layerOrder.get(c.layer)) {
      warn(`${c.id}: depends on higher layer concept ${d}`);
    }
  }
}
for (const t of registry.targets || []) {
  if (!byId.has(t.id)) err(`target ${t.id} is not a concept`);
}

const state = new Map();
function visit(id, stack) {
  state.set(id, 1);
  for (const d of byId.get(id)?.deps || []) {
    if (!byId.has(d)) continue;
    if (state.get(d) === 1) err(`dependency cycle: ${[...stack, id, d].join(" -> ")}`);
    else if (!state.get(d)) visit(d, [...stack, id]);
  }
  state.set(id, 2);
}
for (const c of concepts) if (!state.get(c.id)) visit(c.id, []);

const FIRST_HEADINGS = ["定义", "陈述", "内容"];
const REQUIRED_HEADINGS = ["在论文中的作用", "出处"];
const mathPattern = /\\\[([\s\S]*?)\\\]|\\\(([\s\S]*?)\\\)/g;
const wikiPattern = /\[\[([^\]|]+)(?:\|([^\]]+))?\]\]/g;

let present = 0;
for (const c of concepts) {
  if (only && !only.has(c.id)) continue;
  const file = path.join(conceptDir, `${c.id}.md`);
  if (!fs.existsSync(file)) {
    (allowMissing ? warn : err)(`${c.id}: missing body content/concepts/${c.id}.md`);
    continue;
  }
  present += 1;
  const body = fs.readFileSync(file, "utf8");
  if (/^---\s*$/m.test(body.split("\n")[0])) err(`${c.id}: body must not have front matter`);
  if (/^# /m.test(body)) err(`${c.id}: body must not contain H1 headings`);
  const headings = [...body.matchAll(/^## (.+)$/gm)].map((m) => m[1].trim());
  if (!FIRST_HEADINGS.includes(headings[0])) {
    err(`${c.id}: first H2 must be one of ${FIRST_HEADINGS.join("/")} (got ${headings[0] ?? "none"})`);
  }
  for (const h of REQUIRED_HEADINGS) {
    if (!headings.includes(h)) err(`${c.id}: missing "## ${h}"`);
  }
  const textOnly = body.replace(mathPattern, "");
  if (/(^|[^\\])\$/.test(textOnly)) err(`${c.id}: use \\( \\) and \\[ \\] for math, not $`);
  if (/\\\(|\\\)|\\\[|\\\]/.test(textOnly)) err(`${c.id}: unbalanced math delimiters`);
  for (const m of body.matchAll(mathPattern)) {
    const tex = (m[1] ?? m[2]).trim();
    try {
      katex.renderToString(tex, { displayMode: m[1] !== undefined, throwOnError: true, strict: "ignore" });
    } catch (e) {
      err(`${c.id}: KaTeX error in "${tex.slice(0, 80)}": ${e.message.split("\n")[0]}`);
    }
  }
  for (const m of body.matchAll(wikiPattern)) {
    const target = m[1].trim();
    if (!byId.has(target)) err(`${c.id}: link to unknown concept [[${target}]]`);
  }
  const chars = body.replace(mathPattern, "M").replace(/\s+/g, "").length;
  if (chars < 200) warn(`${c.id}: body is very short (${chars} chars)`);
}

for (const f of fs.existsSync(conceptDir) ? fs.readdirSync(conceptDir) : []) {
  if (f.endsWith(".md") && !byId.has(f.slice(0, -3))) err(`orphan body file concepts/${f}`);
}

const papers = yaml.load(fs.readFileSync(path.join(contentDir, "papers.yaml"), "utf8")).papers;
const paperIndex = JSON.parse(fs.readFileSync(path.join(contentDir, "paper-index.json"), "utf8"));
const paperIds = new Set();
for (const p of papers) {
  if (paperIds.has(p.id)) err(`papers.yaml: duplicate id ${p.id}`);
  paperIds.add(p.id);
  for (const f of ["id", "title", "authors", "venue"]) {
    if (!p[f] || typeof p[f] !== "string") err(`papers.yaml: ${p.id} missing field ${f}`);
  }
  if (!Array.isArray(p.cite) || !p.cite.length) err(`papers.yaml: ${p.id} needs at least one cite prefix`);
  if (p.file) {
    // The PDFs are stored in Git; a copy without one still builds, so a missing file only warns.
    if (!fs.existsSync(path.join(root, "public", "papers", p.file))) warn(`papers.yaml: ${p.id} file public/papers/${p.file} not present`);
    // The site's own paper (own: true) changes with the site, so it has no page index.
    if (!paperIndex[p.id] && !p.own) warn(`papers.yaml: ${p.id} has no page index; run scripts/index_papers.py`);
  }
}

// The book (content/book.yaml, src/book.js): every concept is a section exactly once, every guide
// opens at most one chapter, titles and the short introductions of chapters exist in both languages
// and their formulas render, and the introduction page exists in both languages.
const GUIDES = new Set(["paper-guide", "lean-reading", "errata", "computations", "classification", "borels", "thesis-game"]);
const book = yaml.load(fs.readFileSync(path.join(contentDir, "book.yaml"), "utf8"));
const bookChapters = [...(book.parts ?? []).flatMap((part) => {
  if (!part.title?.zh || !part.title?.en) err(`book.yaml: part ${part.id} needs a title in both languages`);
  return part.chapters ?? [];
}), ...(book.appendices ?? [])];
const placed = new Map(), guides = new Map(), chapterIds = new Set();
const renderable = (where, text) => {
  for (const m of String(text ?? "").matchAll(/\\\(([\s\S]*?)\\\)|\\\[([\s\S]*?)\\\]/g)) {
    try { katex.renderToString(m[1] ?? m[2], { throwOnError: true, strict: "ignore" }); }
    catch { err(`${where}: formula does not render: ${(m[1] ?? m[2]).trim().slice(0, 60)}`); }
  }
  for (const [, id] of String(text ?? "").matchAll(/\[\[([^\]|]+)(?:\|[^\]]+)?\]\]/g)) if (!byId.has(id.trim())) err(`${where}: [[${id}]] is not a concept`);
  for (const [, id] of String(text ?? "").matchAll(/\(#\/book\/([a-z0-9-]+)\)/g)) if (!bookChapters.some((chapter) => chapter.id === id)) err(`${where}: link to unknown chapter ${id}`);
};
for (const chapter of bookChapters) {
  const where = `book.yaml: chapter ${chapter.id}`;
  if (chapterIds.has(chapter.id)) err(`${where}: duplicate chapter id`);
  chapterIds.add(chapter.id);
  if (!chapter.title?.zh || !chapter.title?.en) err(`${where} needs a title in both languages`);
  if (chapter.guide) {
    if (!GUIDES.has(chapter.guide)) err(`${where}: unknown guide ${chapter.guide}`);
    if (guides.has(chapter.guide)) err(`${where}: guide ${chapter.guide} also opens chapter ${guides.get(chapter.guide)}`);
    guides.set(chapter.guide, chapter.id);
  } else if (!chapter.intro?.zh || !chapter.intro?.en) err(`${where} has no guide, so it needs an introduction in both languages`);
  for (const language of ["zh", "en"]) renderable(`${where} intro (${language})`, chapter.intro?.[language]);
  for (const id of chapter.sections ?? []) {
    if (!byId.has(id)) err(`${where}: ${id} is not a concept`);
    else if (placed.has(id)) err(`${where}: ${id} is already a section of chapter ${placed.get(id)}`);
    placed.set(id, chapter.id);
  }
}
for (const concept of concepts) if (!placed.has(concept.id)) err(`book.yaml: concept ${concept.id} is not a section of the book`);
for (const file of ["book/intro.md", "en/book/intro.md"]) {
  const target = path.join(contentDir, file);
  if (!fs.existsSync(target)) err(`content/${file} is missing`);
  else renderable(`content/${file}`, fs.readFileSync(target, "utf8"));
}

// The classification page (content/classification.yaml, src/classification.js): every text exists in
// both languages and renders; a chip has one of the four states (or the mark "literature"); a
// certified chip names registry items, each certified in lean/docs/formalization.json; no other chip
// names any; links to concept pages resolve.
{
  const file = path.join(contentDir, "classification.yaml");
  const data = yaml.load(fs.readFileSync(file, "utf8"));
  const registryFile = path.join(root, "lean", "docs", "formalization.json");
  const leanItems = fs.existsSync(registryFile) ? new Map(JSON.parse(fs.readFileSync(registryFile, "utf8")).items.map((item) => [item.id, item])) : null;
  if (!leanItems) warn("classification.yaml: lean/docs/formalization.json not present, Lean links not checked");
  const STATES = new Set(["certified", "paper", "computed", "none", "literature"]);
  const bilingual = (where, value, { optional = false } = {}) => {
    if (value === undefined && optional) return;
    const pair = value && typeof value === "object" ? value : { zh: value, en: value };
    for (const language of ["zh", "en"]) {
      if (typeof pair[language] !== "string" || !pair[language]) err(`${where}: missing ${language} text`);
      else renderable(`${where} (${language})`, pair[language]);
    }
    if (typeof pair.en === "string" && /[一-鿿]/.test(pair.en.replace(/\\\([\s\S]*?\\\)/g, ""))) err(`${where}: Chinese in the English text`);
  };
  let certifiedChips = 0;
  for (const group of data.status ?? []) {
    const where = `classification.yaml: ${group.id}`;
    bilingual(`${where}.title`, group.title);
    if (group.out) { bilingual(`${where}.note`, group.note); continue; }
    for (const [index, row] of (group.rows ?? []).entries()) {
      bilingual(`${where}[${index}].borel`, row.borel);
      bilingual(`${where}[${index}].roots`, row.roots);
      for (const column of ["dim", "formula", "zeros"]) {
        const chips = row[column];
        if (!Array.isArray(chips) || !chips.length) { err(`${where}[${index}].${column}: no chip`); continue; }
        for (const chip of chips) {
          const at = `${where}[${index}].${column}`;
          if (!STATES.has(chip.state)) err(`${at}: unknown state ${chip.state}`);
          bilingual(`${at} text`, chip.text, { optional: chip.state !== "literature" });
          const id = /^#\/c\/([a-z0-9-]+)$/.exec(chip.href ?? "")?.[1];
          if (chip.href && !id && !/^#\/(lean|computations|borels|book\/[a-z0-9-]+)$/.test(chip.href)) err(`${at}: unexpected link ${chip.href}`);
          if (id && !byId.has(id)) err(`${at}: ${id} is not a concept`);
          if (chip.state === "certified") {
            certifiedChips += 1;
            if (!chip.lean?.length) err(`${at}: a certified chip must name registry items`);
            for (const item of chip.lean ?? []) {
              if (!leanItems) continue;
              const found = leanItems.get(item);
              if (!found) err(`${at}: no registry item ${item}`);
              else if (found.status !== "proved" || !found.certified?.length) err(`${at}: registry item ${item} is not certified`);
            }
          } else if (chip.lean?.length) err(`${at}: only a certified chip names registry items`);
        }
      }
    }
  }
  if (!certifiedChips) err("classification.yaml: no certified chip");
}

// The worked examples (content/worked/, content/worked.yaml, content/en/worked.yaml; src/worked.js):
// every example of the index has its file and its texts in both languages, the texts render, every
// LaTeX string of the data renders, every example is marked computed, and every Lean target it
// cites is a certified declaration of the registry.
{
  const dir = path.join(contentDir, "worked");
  const index = JSON.parse(fs.readFileSync(path.join(dir, "index.json"), "utf8"));
  const zh = yaml.load(fs.readFileSync(path.join(contentDir, "worked.yaml"), "utf8")).examples ?? [];
  const en = yaml.load(fs.readFileSync(path.join(contentDir, "en", "worked.yaml"), "utf8")).examples ?? {};
  const registryFile = path.join(root, "lean", "docs", "formalization.json");
  const certified = fs.existsSync(registryFile)
    ? new Set(JSON.parse(fs.readFileSync(registryFile, "utf8")).items.flatMap((item) => item.certified ?? []))
    : null;
  const ids = new Set(index.map((entry) => entry.id));
  const zhIds = new Set(zh.map((entry) => entry.id));
  for (const id of ids) {
    if (!zhIds.has(id)) err(`worked.yaml: no text for example ${id}`);
    if (!en[id]) err(`en/worked.yaml: no text for example ${id}`);
  }
  for (const id of zhIds) if (!ids.has(id)) err(`worked.yaml: ${id} is not in content/worked/index.json`);
  for (const id of Object.keys(en)) if (!ids.has(id)) err(`en/worked.yaml: ${id} is not in content/worked/index.json`);
  const text = (where, value) => {
    renderable(where, value);
    if (/(^|[^\\])\$/.test(String(value ?? "").replace(/\\\([\s\S]*?\\\)/g, ""))) err(`${where}: use \\( \\) for formulas, not $`);
  };
  for (const entry of zh) { text(`worked.yaml ${entry.id}.note`, entry.note); (entry.extras ?? []).forEach((line, i) => text(`worked.yaml ${entry.id}.extras[${i}]`, line)); }
  for (const [id, entry] of Object.entries(en)) {
    text(`en/worked.yaml ${id}.note`, entry.note);
    (entry.extras ?? []).forEach((line, i) => text(`en/worked.yaml ${id}.extras[${i}]`, line));
    if (/[一-鿿]/.test(`${entry.note} ${(entry.extras ?? []).join(" ")}`.replace(/\\\([\s\S]*?\\\)/g, ""))) err(`en/worked.yaml ${id}: Chinese in the English text`);
  }
  let formulas = 0;
  const walk = (where, value, key = "") => {
    if (Array.isArray(value)) value.forEach((item, i) => walk(`${where}[${i}]`, item, key));
    else if (value && typeof value === "object") for (const [k, v] of Object.entries(value)) walk(`${where}.${k}`, v, k);
    else if (typeof value === "string" && /latex/.test(key)) {
      formulas += 1;
      try { katex.renderToString(value, { throwOnError: true, strict: "ignore" }); }
      catch (e) { err(`${where}: KaTeX error: ${e.message.split("\n")[0]}`); }
    }
  };
  for (const id of ids) {
    const file = path.join(dir, `${id}.json`);
    if (!fs.existsSync(file)) { err(`content/worked/${id}.json is missing`); continue; }
    const data = JSON.parse(fs.readFileSync(file, "utf8"));
    if (data.status !== "computed") err(`content/worked/${id}.json: status must be "computed"`);
    walk(`worked/${id}`, data);
    if (certified) for (const name of data.lean_targets ?? []) {
      if (!certified.has(`OddSingularVector.${name}`)) err(`content/worked/${id}.json: Lean target ${name} is not a certified declaration of the registry`);
    }
  }
  walk("worked/index", index);
  if (formulas < 100) warn(`content/worked: only ${formulas} formulas found`);

  // The exceptional types (computations/exceptional/site/, read by src/worked.js; the texts under
  // `exceptional` and `cases` of the two worked.yaml): every example has its file, its texts in both
  // languages, and the case its file names; every case of the experiment has a label in both
  // languages; every LaTeX string renders; every file is marked computed.
  const excDir = path.join(root, "computations", "exceptional", "site");
  const excIndex = JSON.parse(fs.readFileSync(path.join(excDir, "index.json"), "utf8"));
  const excExperiment = JSON.parse(fs.readFileSync(path.join(excDir, "experiment.json"), "utf8"));
  const zhAll = yaml.load(fs.readFileSync(path.join(contentDir, "worked.yaml"), "utf8"));
  const enAll = yaml.load(fs.readFileSync(path.join(contentDir, "en", "worked.yaml"), "utf8"));
  const zhExc = zhAll.exceptional ?? [], enExc = enAll.exceptional ?? {};
  const zhCases = zhAll.cases ?? [], enCases = enAll.cases ?? {};
  const excIds = new Set(excIndex.map((entry) => entry.id));
  const zhExcIds = new Set(zhExc.map((entry) => entry.id));
  for (const id of excIds) {
    if (!zhExcIds.has(id)) err(`worked.yaml: no text for exceptional example ${id}`);
    if (!enExc[id]) err(`en/worked.yaml: no text for exceptional example ${id}`);
  }
  for (const id of zhExcIds) if (!excIds.has(id)) err(`worked.yaml: ${id} is not in computations/exceptional/site/index.json`);
  for (const id of Object.keys(enExc)) if (!excIds.has(id)) err(`en/worked.yaml: ${id} is not in computations/exceptional/site/index.json`);
  for (const id of [...ids].filter((id) => excIds.has(id))) err(`worked: example id ${id} is used twice`);
  const english = (where, value) => {
    text(where, value);
    if (/[一-鿿]/.test(String(value ?? "").replace(/\\\([\s\S]*?\\\)/g, ""))) err(`${where}: Chinese in the English text`);
  };
  for (const entry of zhExc) {
    for (const key of ["note", "coordinates", "status"]) text(`worked.yaml exceptional ${entry.id}.${key}`, entry[key]);
    (entry.extras ?? []).forEach((line, i) => text(`worked.yaml exceptional ${entry.id}.extras[${i}]`, line));
    if (!entry.algebra) err(`worked.yaml exceptional ${entry.id}: no algebra`);
    try { katex.renderToString(entry.borel_latex ?? "", { throwOnError: true, strict: "ignore" }); }
    catch (e) { err(`worked.yaml exceptional ${entry.id}.borel_latex: KaTeX error: ${e.message.split("\n")[0]}`); }
    const file = path.join(excDir, `${entry.id}.json`);
    if (fs.existsSync(file) && JSON.parse(fs.readFileSync(file, "utf8")).case !== entry.case) err(`worked.yaml exceptional ${entry.id}: case ${entry.case} is not the case of its data`);
  }
  for (const [id, entry] of Object.entries(enExc)) {
    for (const key of ["note", "coordinates", "status"]) english(`en/worked.yaml exceptional ${id}.${key}`, entry[key]);
    (entry.extras ?? []).forEach((line, i) => english(`en/worked.yaml exceptional ${id}.extras[${i}]`, line));
  }
  const caseIds = new Set(zhCases.map((entry) => entry.id));
  for (const row of excExperiment.rows ?? []) if (!caseIds.has(row.case)) err(`worked.yaml cases: no label for case ${row.case}`);
  for (const entry of zhCases) {
    text(`worked.yaml cases ${entry.id}.label`, entry.label);
    if (!enCases[entry.id]) err(`en/worked.yaml cases: no label for ${entry.id}`);
    else english(`en/worked.yaml cases ${entry.id}.label`, enCases[entry.id].label);
    try { katex.renderToString(entry.simple_roots_latex ?? "", { throwOnError: true, strict: "ignore" }); }
    catch (e) { err(`worked.yaml cases ${entry.id}.simple_roots_latex: KaTeX error: ${e.message.split("\n")[0]}`); }
    if (!(excExperiment.rows ?? []).some((row) => row.case === entry.id)) err(`worked.yaml cases: ${entry.id} has no rows in the experiment`);
  }
  for (const id of excIds) {
    const file = path.join(excDir, `${id}.json`);
    if (!fs.existsSync(file)) { err(`computations/exceptional/site/${id}.json is missing`); continue; }
    const data = JSON.parse(fs.readFileSync(file, "utf8"));
    if (data.status !== "computed") err(`computations/exceptional/site/${id}.json: status must be "computed"`);
    walk(`exceptional/${id}`, data);
  }
  walk("exceptional/index", excIndex);
  walk("exceptional/experiment", excExperiment);
}

for (const w of warnings) console.log(`warn: ${w}`);
for (const e of errors) console.log(`error: ${e}`);
const scope = only ? `${only.size} selected` : `${concepts.length}`;
console.log(`checked ${scope} concepts, ${present} bodies present, ${errors.length} errors, ${warnings.length} warnings`);
process.exit(errors.length ? 1 : 0);
