// Checks lean/docs/formalization.json (the registry exported from the Lean project in lean/ by
// `python3 scripts/export_formalization.py`): shape, cross references, formulas, that its line
// numbers point at the declarations in the Lean sources, and the site's own links to it
// (content/lean-concepts.yaml, content/computations.yaml). The three states the site keeps apart
// are checked here too: a certified target is a declaration of a Challenge file whose item is
// proved; a stated item has no certified target.
// Usage: node scripts/check_formalization.mjs [file]
import { execFileSync } from "node:child_process";
import { existsSync, readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import katex from "katex";
import yaml from "js-yaml";

import { STATUS_LABEL, KIND_LABEL, PAPER_STATUS, certifiedTargets, challengeConfig } from "../formalization/model.js";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
export const leanCheckout = path.join(root, "lean");
// Mathlib as the Lean project builds it (absent unless lean/ has been built).
const mathlibCheckout = path.join(leanCheckout, ".lake/packages/mathlib");
const file = process.argv[2] ?? path.join(leanCheckout, "docs/formalization.json");

const mathPattern = /\\\[([\s\S]*?)\\\]|\\\(([\s\S]*?)\\\)/g;

export function checkFormalization(data, conceptIds) {
  const errors = [];
  const fail = message => errors.push(message);
  if (data.schemaVersion !== 2) fail(`unsupported schemaVersion ${data.schemaVersion}`);
  for (const key of ["paper", "repository", "toolchain"]) if (!data[key]) fail(`missing ${key}`);
  // A commit hash, or "main" in a registry exported before the commit that contains it existed.
  if (!/^(?:[0-9a-f]{40}|main)$/.test(data.source?.commit ?? "")) fail("source.commit is neither a commit hash nor main");
  const groups = new Set((data.groups ?? []).map(group => group.id));
  const ids = new Set();
  for (const item of data.items ?? []) {
    if (ids.has(item.id)) fail(`duplicate item ${item.id}`);
    ids.add(item.id);
  }
  const checkText = (where, text) => {
    for (const match of String(text ?? "").matchAll(mathPattern)) {
      const tex = (match[1] ?? match[2]).trim();
      try { katex.renderToString(tex, { displayMode: match[1] !== undefined, throwOnError: true, strict: "ignore" }); }
      catch (error) { fail(`${where}: formula does not render: ${tex.slice(0, 60)} (${error.message})`); }
    }
    // Code spans and blocks are not links.
    const prose = String(text ?? "").replace(/```[\s\S]*?```/g, "").replace(/`[^`\n]*`/g, "");
    for (const [, id] of prose.matchAll(/\[\[([^\]|]+)(?:\|[^\]]+)?\]\]/g))
      if (!conceptIds.has(id.trim())) fail(`${where}: [[${id}]] is not a concept of the site`);
    for (const [, id] of prose.matchAll(/\(#\/item\/([a-z0-9-]+)\)/g))
      if (!ids.has(id)) fail(`${where}: link to unknown item ${id}`);
  };
  for (const group of data.groups ?? []) checkText(`group ${group.id}`, group.summary);
  for (const item of data.items ?? []) {
    const where = `item ${item.id}`;
    if (!/^[a-z0-9-]+$/.test(item.id)) fail(`${where}: id must be lowercase letters, digits and dashes`);
    if (!item.title) fail(`${where}: missing title`);
    if (!groups.has(item.group)) fail(`${where}: unknown group ${item.group}`);
    if (!(item.status in STATUS_LABEL)) fail(`${where}: unknown status ${item.status}`);
    if (!(item.kind in KIND_LABEL)) fail(`${where}: unknown kind ${item.kind}`);
    for (const id of item.concepts ?? []) if (!conceptIds.has(id)) fail(`${where}: unknown concept ${id}`);
    for (const id of item.uses ?? []) if (!ids.has(id)) fail(`${where}: uses unknown item ${id}`);
    for (const id of item.usedBy ?? []) if (!ids.has(id)) fail(`${where}: usedBy unknown item ${id}`);
    if (item.status === "proved" && !(item.lean ?? []).length) fail(`${where}: proved without a Lean declaration`);
    for (const entry of item.lean ?? []) {
      if (!entry.name || !entry.file || !Number.isInteger(entry.line) || !entry.code)
        fail(`${where}: incomplete Lean declaration ${entry.name ?? "?"}`);
    }
    if (item.certified !== undefined && !Array.isArray(item.certified)) fail(`${where}: certified must be a list`);
    for (const target of certifiedTargets(item)) {
      const entry = (item.lean ?? []).find(decl => decl.name === target);
      if (!entry) fail(`${where}: certified target ${target} is not among its declarations`);
      else if (!/^Challenge\//.test(entry.file)) fail(`${where}: certified target ${target} is not in a Challenge file`);
    }
    // The three states: only a proved item can be certified; a stated item has no proof.
    if (certifiedTargets(item).length && item.status !== "proved") fail(`${where}: certified but its status is ${item.status}`);
    checkText(where, item.summary);
    checkText(where, item.notes);
  }
  // No cycles among the dependencies: the dependency graph is drawn as a layered graph.
  const state = new Map();
  const byId = new Map((data.items ?? []).map(item => [item.id, item]));
  const visit = id => {
    if (state.get(id) === "done") return;
    if (state.get(id) === "open") { fail(`dependency cycle through ${id}`); return; }
    state.set(id, "open");
    for (const used of byId.get(id)?.uses ?? []) if (byId.has(used)) visit(used);
    state.set(id, "done");
  };
  for (const id of ids) visit(id);
  // The inventory of the paper's numbered items.
  const sections = new Set((data.paperSections ?? []).map(section => section.id));
  if (!(data.paperItems ?? []).length) fail("missing paperItems");
  for (const entry of data.paperItems ?? []) {
    const where = `paper item ${entry.label}`;
    if (!entry.label || !entry.title) fail(`${where}: missing label or title`);
    if (!sections.has(entry.section)) fail(`${where}: unknown section ${entry.section}`);
    if (!(entry.status in PAPER_STATUS)) fail(`${where}: unknown status ${entry.status}`);
    for (const id of entry.items ?? []) if (!ids.has(id)) fail(`${where}: refers to unknown item ${id}`);
    checkText(where, entry.title);
    checkText(where, entry.note);
  }
  return errors;
}

/**
 * The text of `file` (relative to the Lean project `checkout`) as it was at `commit`, read with
 * git, or the file on disk when there is no such commit (no git, a copy without history). The
 * registry describes the sources at the commit it was exported from; in a checkout shared with
 * the Lean session, lean/ may already have newer, uncommitted changes.
 */
export function leanSource(checkout, file, commit = null) {
  if (commit && /^[0-9a-f]{40}$/.test(commit)) {
    try {
      const top = execFileSync("git", ["rev-parse", "--show-toplevel"], { cwd: checkout, encoding: "utf8" }).trim();
      const rel = path.relative(top, path.join(checkout, file)).split(path.sep).join("/");
      return execFileSync("git", ["show", `${commit}:${rel}`], { cwd: top, encoding: "utf8", stdio: ["ignore", "pipe", "ignore"], maxBuffer: 1 << 26 });
    } catch {}
  }
  const source = path.join(checkout, file);
  return existsSync(source) ? readFileSync(source, "utf8") : null;
}

/** Checks the line numbers of the registry against the Lean sources (the project in lean/) at the
 * commit the registry was exported from. */
export function checkAgainstCheckout(data, checkout, commit = data.source?.commit ?? null) {
  const errors = [];
  const sources = new Map();
  for (const item of data.items ?? []) for (const entry of item.lean ?? []) {
    if (!sources.has(entry.file)) sources.set(entry.file, leanSource(checkout, entry.file, commit)?.split("\n") ?? null);
    const lines = sources.get(entry.file);
    if (!lines) { errors.push(`item ${item.id}: ${entry.file} is not in lean/`); continue; }
    const short = entry.name.split(".").pop();
    if (!(lines[entry.line - 1] ?? "").includes(short))
      errors.push(`item ${item.id}: ${entry.name} is not at lean/${entry.file}:${entry.line}`);
  }
  // The comparator configuration the site names for each certified target exists and lists it.
  for (const item of data.items ?? []) for (const target of certifiedTargets(item)) {
    const config = challengeConfig(item, target);
    const text = leanSource(checkout, config, commit);
    let names = null;
    try { names = text ? JSON.parse(text).theorem_names ?? [] : null; } catch { names = null; }
    if (!names) errors.push(`item ${item.id}: lean/${config} (for ${target}) is missing or not JSON`);
    else if (!names.includes(target)) errors.push(`item ${item.id}: lean/${config} does not list ${target}`);
  }
  return errors;
}

const DECLARATION_HEAD = /^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:noncomputable\s+)?(?:theorem|lemma|def|structure|inductive|abbrev|instance)\s+([^\s({[:]+)/;

/**
 * Checks content/lean-concepts.yaml (`spec`) and its English notes `english`: every key is a
 * concept of the site; every item is in the registry `data`; an entry with declarations or Mathlib
 * code has a note; every note has an English note; every declaration is in the registry or, with
 * `file`, declared in that file of `checkout`; every Mathlib entry has a name, a module and code,
 * and, when `mathlib` (the Mathlib checkout) is given, the module exists and every code line
 * occurs in it.
 */
export function checkLeanConcepts(data, conceptIds, spec, english, checkout = leanCheckout, mathlib = null, commit = data.source?.commit ?? null) {
  const errors = [];
  const itemIds = new Set((data.items ?? []).map(item => item.id));
  const registered = new Set();
  for (const item of data.items ?? []) for (const entry of item.lean ?? []) {
    registered.add(entry.name);
    registered.add(entry.name.replace(/^OddSingularVector\./, ""));
  }
  const declaredIn = new Map();
  const declared = file => {
    if (!declaredIn.has(file)) {
      const text = leanSource(checkout, file, commit);
      declaredIn.set(file, text === null ? null : new Set(text.split("\n").map(line => DECLARATION_HEAD.exec(line)?.[1]).filter(Boolean)));
    }
    return declaredIn.get(file);
  };
  const concepts = spec?.concepts ?? {};
  for (const [id, entry] of Object.entries(concepts)) {
    const where = `lean-concepts ${id}`;
    if (!conceptIds.has(id)) errors.push(`${where}: no such concept`);
    for (const item of entry?.items ?? []) if (!itemIds.has(item)) errors.push(`${where}: no such item ${item}`);
    if (!entry?.note?.trim()) {
      if (entry?.decls?.length || entry?.mathlib?.length) errors.push(`${where}: declarations without a note`);
      if (!entry?.items?.length) errors.push(`${where}: neither items nor a note`);
      continue;
    }
    if (!english?.concepts?.[id]?.note?.trim()) errors.push(`${where}: no English note`);
    for (const [, item] of String(entry.note).matchAll(/\(#\/item\/([a-z0-9-]+)\)/g)) if (!itemIds.has(item)) errors.push(`${where}: link to unknown item ${item}`);
    for (const [, concept] of String(entry.note).replace(/`[^`\n]*`/g, "").matchAll(/\[\[([^\]|]+)(?:\|[^\]]+)?\]\]/g)) if (!conceptIds.has(concept.trim())) errors.push(`${where}: [[${concept}]] is not a concept`);
    for (const raw of entry?.decls ?? []) {
      const decl = typeof raw === "string" ? { name: raw } : raw ?? {};
      if (!decl.name) { errors.push(`${where}: a declaration without a name`); continue; }
      if (decl.file) {
        const names = declared(decl.file);
        const parts = decl.name.split(".");
        if (!names) errors.push(`${where}: ${decl.file} is not in lean/`);
        else if (!parts.some((_, start) => names.has(parts.slice(start).join("."))))
          errors.push(`${where}: ${decl.name} is not declared in lean/${decl.file}`);
      } else if (!registered.has(decl.name)) errors.push(`${where}: ${decl.name} is not in the registry (give its file)`);
    }
    for (const decl of entry?.mathlib ?? []) {
      if (!decl?.name || !decl?.module || !decl?.code) { errors.push(`${where}: a Mathlib entry needs name, module and code`); continue; }
      if (!mathlib) continue;
      const source = path.join(mathlib, `${decl.module.replaceAll(".", "/")}.lean`);
      if (!existsSync(source)) { errors.push(`${where}: Mathlib module ${decl.module} not found`); continue; }
      // A line may leave out a leading attribute such as `@[no_expose]`.
      const lines = new Set(readFileSync(source, "utf8").split("\n")
        .flatMap(line => [line.trim(), line.trim().replace(/^@\[[^\]]*\]\s*/, "")]));
      for (const line of decl.code.split("\n").map(text => text.trim()).filter(Boolean))
        if (!lines.has(line)) errors.push(`${where}: ${decl.name}: line not in ${decl.module}: ${line}`);
    }
  }
  for (const id of Object.keys(english?.concepts ?? {}))
    if (!concepts[id]?.note) errors.push(`lean-concepts (English) ${id}: no such entry with a note`);
  return errors;
}

/**
 * Checks content/computations.yaml: ids unique; every concept, item and paper label exists; the
 * script location is known; formulas render. These are the "computed only" entries of the site.
 */
export function checkComputations(spec, data, conceptIds) {
  const errors = [];
  const itemIds = new Set((data.items ?? []).map(item => item.id));
  const labels = new Set((data.paperItems ?? []).map(entry => entry.label));
  const seen = new Set();
  for (const entry of spec?.computations ?? []) {
    const where = `computation ${entry.id}`;
    if (!entry.id || seen.has(entry.id)) errors.push(`${where}: missing or duplicate id`);
    seen.add(entry.id);
    for (const key of ["title", "claim", "scale", "result", "script"]) if (!entry[key]) errors.push(`${where}: missing ${key}`);
    if (!["repo", "research"].includes(entry.location)) errors.push(`${where}: location must be repo or research`);
    if (entry.location === "repo" && !existsSync(path.join(root, entry.script.split(/\s+/).find(part => part.includes("/")) ?? "")))
      errors.push(`${where}: script ${entry.script} is not in this repository`);
    for (const id of entry.concepts ?? []) if (!conceptIds.has(id)) errors.push(`${where}: unknown concept ${id}`);
    for (const id of entry.items ?? []) if (!itemIds.has(id)) errors.push(`${where}: unknown item ${id}`);
    for (const label of entry.paper ?? []) if (!labels.has(label)) errors.push(`${where}: unknown paper item ${label}`);
    for (const key of ["title", "claim", "scale", "result", "note"]) {
      for (const match of String(entry[key] ?? "").matchAll(mathPattern)) {
        const tex = (match[1] ?? match[2]).trim();
        try { katex.renderToString(tex, { displayMode: match[1] !== undefined, throwOnError: true, strict: "ignore" }); }
        catch { errors.push(`${where}.${key}: formula does not render: ${tex.slice(0, 60)}`); }
      }
    }
  }
  return errors;
}

/**
 * Checks the marks {{lean:<name>}} of the site's texts (concept pages and guides, Chinese and
 * English): every name is a declaration of the registry (without the namespace). `texts` maps a
 * place to its text.
 */
export function checkLeanMarks(data, texts) {
  const names = new Set();
  for (const item of data.items ?? []) for (const entry of item.lean ?? []) names.add(entry.name.replace(/^OddSingularVector\./, ""));
  const errors = [];
  for (const [where, text] of texts)
    for (const [, name] of String(text).matchAll(/\{\{lean:([^}]*)\}\}/g))
      if (!names.has(name)) errors.push(`${where}: {{lean:${name}}} is not a declaration of the registry`);
  return errors;
}

/** The concept pages and guides of the site, Chinese and English, as [place, text]. */
export function siteTexts() {
  const texts = [];
  for (const dir of ["content/concepts", "content/overview", "content/en/concepts", "content/en/overview"]) {
    const full = path.join(root, dir);
    if (!existsSync(full)) continue;
    for (const name of readdirSync(full).filter(file => file.endsWith(".md"))) texts.push([`${dir}/${name}`, readFileSync(path.join(full, name), "utf8")]);
  }
  return texts;
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const data = JSON.parse(readFileSync(file, "utf8"));
  const registry = yaml.load(readFileSync(path.join(root, "content/registry.yaml"), "utf8"));
  const conceptIds = new Set(registry.concepts.map(concept => concept.id));
  const errors = [
    ...checkFormalization(data, conceptIds),
    ...checkAgainstCheckout(data, leanCheckout),
    ...checkLeanConcepts(
      data,
      conceptIds,
      yaml.load(readFileSync(path.join(root, "content/lean-concepts.yaml"), "utf8")),
      yaml.load(readFileSync(path.join(root, "content/en/lean-concepts.yaml"), "utf8")),
      leanCheckout,
      existsSync(mathlibCheckout) ? mathlibCheckout : null,
    ),
    ...checkComputations(yaml.load(readFileSync(path.join(root, "content/computations.yaml"), "utf8")), data, conceptIds),
    ...checkLeanMarks(data, siteTexts()),
  ];
  for (const error of errors) console.error(`error: ${error}`);
  try {
    // Differences between the export commit and the working tree, outside the exported registry.
    const changed = execFileSync("git", ["diff", "--name-only", data.source.commit, "--", ".", ":(exclude)docs/formalization.json"], { cwd: leanCheckout, encoding: "utf8" }).trim();
    const untracked = execFileSync("git", ["ls-files", "--others", "--exclude-standard", "--", "."], { cwd: leanCheckout, encoding: "utf8" }).trim();
    if (changed || untracked)
      console.log(`note: lean/ has changed since the registry was exported (commit ${data.source.commit.slice(0, 7)}); line numbers were checked at that commit. Re-export the registry (lean/scripts/export_formalization.py) once the Lean changes are committed.`);
  } catch {}
  const proved = data.items.filter(item => item.status === "proved").length;
  const targets = data.items.reduce((sum, item) => sum + certifiedTargets(item).length, 0);
  console.log(`Formalization: ${data.items.length} items (${proved} proved, ${targets} certified targets), ${data.paperItems?.length ?? 0} paper items, ` +
    `line numbers checked against lean/, concept sections and computations checked${existsSync(mathlibCheckout) ? " (Mathlib code against lean/.lake)" : ""}, ${errors.length} errors.`);
  process.exit(errors.length ? 1 : 0);
}
