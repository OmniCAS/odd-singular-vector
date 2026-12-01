// Copies the site's own PDFs into public/papers/: every paper in content/papers.yaml with
// `own: true`, a `source` (a path in this repository, e.g. paper/main.pdf) and a `file` is copied from
// the source to public/papers/<file>. The paper changes with the site, so no hash is recorded; the copy
// runs at the start of `npm run build` and `npm run dev`, and a build always carries the PDF of its
// commit. The copies are git-ignored (.gitignore: public/papers/*.pdf).
// Usage: node scripts/copy-book-papers.mjs
import { copyFileSync, existsSync, mkdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import yaml from "js-yaml";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const papers = yaml.load(readFileSync(path.join(root, "content/papers.yaml"), "utf8")).papers
  .filter(paper => paper.own && paper.source && paper.file);
mkdirSync(path.join(root, "public/papers"), { recursive: true });
for (const { id, source, file } of papers) {
  const from = path.join(root, source);
  if (!existsSync(from)) {
    console.error(`content/papers.yaml: ${id}: the source ${source} does not exist`);
    process.exit(1);
  }
  copyFileSync(from, path.join(root, "public/papers", file));
}
console.log(`Own PDFs: ${papers.length} copied into public/papers/ (${papers.map(paper => paper.file).join(", ")})`);
