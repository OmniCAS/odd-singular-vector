// Checks a rule of this repository: one word may appear nowhere in it, in any letter case. The word
// is spelled here only through its letters, so that this file passes its own check. Scans every
// file Git tracks or would track (not node_modules/, dist/, the Lean build directories), or, outside
// a Git checkout, the site's own folders.
import { execFileSync } from "node:child_process";
import { existsSync, readFileSync, readdirSync, statSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const word = String.fromCharCode(115, 101, 101, 100);
const pattern = new RegExp(word, "i");

function listFiles() {
  try {
    const out = execFileSync("git", ["ls-files", "--cached", "--others", "--exclude-standard", "-z"], { cwd: root, encoding: "utf8", maxBuffer: 1 << 26 });
    return out.split("\0").filter(Boolean);
  } catch {
    const result = [];
    const walk = dir => {
      for (const name of readdirSync(path.join(root, dir))) {
        const rel = path.join(dir, name);
        if (["node_modules", "dist", ".lake", ".tools", ".git"].includes(name)) continue;
        if (statSync(path.join(root, rel)).isDirectory()) walk(rel); else result.push(rel);
      }
    };
    for (const dir of ["content", "src", "formalization", "scripts", "public"]) if (existsSync(path.join(root, dir))) walk(dir);
    for (const file of ["README.md", "index.html", "package.json", "vite.config.js"]) if (existsSync(path.join(root, file))) result.push(file);
    return result;
  }
}

const hits = [];
let scanned = 0;
for (const file of listFiles()) {
  if (pattern.test(file)) hits.push(`${file} (file name)`);
  const full = path.join(root, file);
  if (!existsSync(full) || !statSync(full).isFile()) continue;
  const buffer = readFileSync(full);
  if (buffer.includes(0)) continue; // binary
  scanned += 1;
  const lines = buffer.toString("utf8").split("\n");
  lines.forEach((line, index) => { if (pattern.test(line)) hits.push(`${file}:${index + 1}`); });
}
for (const hit of hits) console.error(`error: forbidden word at ${hit}`);
console.log(`Words: ${scanned} text files scanned, ${hits.length} occurrences of the forbidden word.`);
process.exit(hits.length ? 1 : 0);
