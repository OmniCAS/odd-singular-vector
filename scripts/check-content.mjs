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
    if (!paperIndex[p.id]) warn(`papers.yaml: ${p.id} has no page index; run scripts/index_papers.py`);
  }
}

for (const w of warnings) console.log(`warn: ${w}`);
for (const e of errors) console.log(`error: ${e}`);
const scope = only ? `${only.size} selected` : `${concepts.length}`;
console.log(`checked ${scope} concepts, ${present} bodies present, ${errors.length} errors, ${warnings.length} warnings`);
process.exit(errors.length ? 1 : 0);
