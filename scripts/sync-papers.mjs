// Copies the paper PDFs into public/papers/ from a local folder and checks every file against
// the SHA-256 recorded in content/papers.yaml. The PDFs are stored in Git; this replaces them.
// Usage: node scripts/sync-papers.mjs <folder containing the PDFs>
import { copyFileSync, existsSync, mkdirSync, readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import path from "node:path";
import { fileURLToPath } from "node:url";

import yaml from "js-yaml";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const from = process.argv[2];
if (!from) {
  console.error("Usage: node scripts/sync-papers.mjs <folder containing the PDFs>");
  process.exit(2);
}
const sha256 = file => createHash("sha256").update(readFileSync(file)).digest("hex");
const papers = yaml.load(readFileSync(path.join(root, "content/papers.yaml"), "utf8")).papers
  .filter(paper => paper.file && paper.sha256);
mkdirSync(path.join(root, "public/papers"), { recursive: true });
let copied = 0, present = 0;
const missing = [], mismatched = [];
for (const { file, sha256: digest } of papers) {
  const target = path.join(root, "public/papers", file);
  if (existsSync(target) && sha256(target) === digest) { present++; continue; }
  const source = path.join(path.resolve(from), file);
  if (!existsSync(source)) { missing.push(file); continue; }
  if (sha256(source) !== digest) { mismatched.push(file); continue; }
  copyFileSync(source, target);
  copied++;
}
console.log(`Papers: ${copied} copied, ${present} already present, ${missing.length} missing, ${mismatched.length} with different bytes (of ${papers.length}).`);
for (const name of missing) console.log(`  missing: ${name}`);
for (const name of mismatched) console.log(`  different bytes, not copied: ${name}`);
process.exit(mismatched.length ? 1 : 0);
