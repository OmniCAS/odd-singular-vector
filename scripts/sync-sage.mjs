#!/usr/bin/env node
// Copies the data of the SageMath experiments into content/sage/ (the pages #/experiments,
// #/exp/<id>, #/cases, #/case/<id>). The data are made by the repository SingularVector.sage (its
// experiments/ scripts write data/experiments/<id>.json and data/cases/<id>.json); this site only
// shows them. Usage:
//
//   node scripts/sync-sage.mjs <checkout of SingularVector.sage>
//
// The files are copied unchanged, except that data/experiments/legacy-comparison.jsonl becomes a
// JSON array. content/sage/experiments/index.json (the records without their rows, for the list
// page) and content/sage/source.json (repository, branch, commit) are written here. The checkout
// must be clean under data/, so that the commit recorded is the commit the data come from.
import { execFileSync } from "node:child_process";
import { existsSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const checkout = process.argv[2] && path.resolve(process.argv[2]);
if (!checkout || !existsSync(path.join(checkout, "data", "experiments"))) {
  console.error("usage: node scripts/sync-sage.mjs <checkout of SingularVector.sage>");
  process.exit(2);
}
const git = (...args) => execFileSync("git", ["-C", checkout, ...args], { encoding: "utf8" }).trim();
if (git("status", "--porcelain", "--", "data")) {
  console.error("data/ has uncommitted changes in the checkout; commit them first");
  process.exit(1);
}

const target = path.join(root, "content", "sage");
for (const sub of ["experiments", "cases"]) {
  rmSync(path.join(target, sub), { recursive: true, force: true });
  mkdirSync(path.join(target, sub), { recursive: true });
}
const read = file => readFileSync(file, "utf8");
const out = (file, text) => writeFileSync(path.join(target, file), text.endsWith("\n") ? text : `${text}\n`);

const experimentDir = path.join(checkout, "data", "experiments");
const index = [];
for (const name of readdirSync(experimentDir).sort()) {
  const file = path.join(experimentDir, name);
  if (name.endsWith(".json")) {
    const record = JSON.parse(read(file));
    out(`experiments/${name}`, read(file));
    const { rows, ...meta } = record;
    index.push({ ...meta, rows: rows?.length ?? 0 });
  } else if (name.endsWith(".jsonl")) {
    const rows = read(file).split("\n").filter(line => line.trim()).map(line => JSON.parse(line));
    out(`experiments/${name.replace(/\.jsonl$/, ".json")}`, JSON.stringify(rows, null, 1));
  }
}
out("experiments/index.json", JSON.stringify(index, null, 1));

const caseDir = path.join(checkout, "data", "cases");
for (const name of readdirSync(caseDir).sort()) if (name.endsWith(".json")) out(`cases/${name}`, read(path.join(caseDir, name)));

const remote = (() => { try { return git("remote", "get-url", "origin"); } catch { return ""; } })();
out("source.json", JSON.stringify({
  repository: /github\.com[:/](.+?)(?:\.git)?$/.exec(remote)?.[1] ?? "OmniCAS/SingularVector.sage",
  branch: git("rev-parse", "--abbrev-ref", "HEAD"),
  commit: git("rev-parse", "HEAD"),
  committed: git("log", "-1", "--format=%cI"),
}, null, 1));
console.log(`content/sage: ${index.length} experiments, ${readdirSync(path.join(target, "cases")).length - 1} cases from ${git("rev-parse", "--short", "HEAD")}`);
