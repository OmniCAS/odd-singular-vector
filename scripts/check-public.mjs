// Checks what the site publishes: no symlinks or credentials in the published folders, the paper
// PDFs (not kept in Git; a missing one only warns) have the bytes recorded in content/papers.yaml,
// and the page anchors of the paper that were checked by hand are unchanged.
import fs from 'node:fs';
import path from 'node:path';
import { createHash } from 'node:crypto';
import { fileURLToPath } from 'node:url';
import yaml from 'js-yaml';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
// Credentials that must never be published (API keys, tokens).
const secret = /\bsk-[A-Za-z0-9_-]{20,}|\bghp_[A-Za-z0-9]{20,}|\bgithub_pat_[A-Za-z0-9_]{20,}|-----BEGIN [A-Z ]*PRIVATE KEY-----/;
let files = 0;
function scan(directory) {
  for (const item of fs.readdirSync(directory, { withFileTypes: true })) {
    const file = path.join(directory, item.name);
    if (item.isSymbolicLink()) throw Error('Published content must not contain symlinks: ' + path.relative(root, file));
    if (item.isDirectory()) scan(file);
    else if (/\.(?:md|yaml|json|js|css|html)$/.test(file)) {
      if (secret.test(fs.readFileSync(file, 'utf8'))) throw Error('Credential in published content: ' + path.relative(root, file));
      files++;
    }
  }
}
for (const folder of ['content', 'src', 'public', 'formalization']) if (fs.existsSync(path.join(root, folder))) scan(path.join(root, folder));

const allPapers = yaml.load(fs.readFileSync(path.join(root, 'content/papers.yaml'), 'utf8')).papers;
// The site's own PDFs (`own: true`, `source`: a path in this repository, copied at build time by
// scripts/copy-book-papers.mjs) change with the site: no hash is pinned and no redistribution licence
// is required, but the source must exist and the attribution, licence and url fields must be filled in.
for (const paper of allPapers) {
  if (!paper.own) {
    if (paper.source) throw Error('content/papers.yaml: ' + paper.id + ': only own work (own: true) is copied from a source in this repository');
    continue;
  }
  if (!paper.source || !paper.file) throw Error('content/papers.yaml: ' + paper.id + ' is own work and needs source (a path in this repository) and file');
  if (!fs.existsSync(path.join(root, paper.source))) throw Error('content/papers.yaml: ' + paper.id + ': the source ' + paper.source + ' does not exist');
  if (paper.sha256) throw Error('content/papers.yaml: ' + paper.id + ' is own work and changes with the site; it has no sha256');
  for (const key of ['attribution', 'license', 'url']) if (!paper[key]) throw Error('content/papers.yaml: ' + paper.id + ' is own work and needs ' + key);
}

// A missing PDF only disables its reader; a PDF whose bytes differ from the record is an error.
const papers = allPapers.filter(paper => paper.file && paper.sha256);
let absent = 0;
for (const { file, sha256 } of papers) {
  const target = path.join(root, 'public/papers', file);
  if (!fs.existsSync(target)) { absent++; console.log(`warn: public/papers/${file} is not present (copy it in with npm run papers -- <folder>)`); continue; }
  if (createHash('sha256').update(fs.readFileSync(target)).digest('hex') !== sha256) throw Error('PDF bytes differ from content/papers.yaml: ' + file);
}
console.log(`Published content: ${files} files checked; PDF hashes match (${papers.length - absent} of ${papers.length} PDFs present)`);
const index = JSON.parse(fs.readFileSync(path.join(root, 'content/paper-index.json'), 'utf8'));
// Checked by hand in the PDF of arXiv:1903.04683v1 (9 pages): Theorem 1 opens p.4, Example 10 p.9,
// Conjecture 8 and Remark 7 are on p.7, and section 2.3 opens on p.6.
const labels = index['llw-2019'].labels;
if (labels['theorem 1'] !== 4 || labels['example 10'] !== 9 || labels['conjecture 8'] !== 7 || labels['remark 7'] !== 7 || labels['section 2.3'] !== 6)
  throw Error('Verified PDF anchors changed');
