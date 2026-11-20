// Build/deployment inventory. Contains only canonical public page keys, never credentials.
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import yaml from 'js-yaml';
import { commentPages } from '../src/comment-routing.js';
export function getCommentPages(root=fileURLToPath(new URL('../',import.meta.url))) {
  const y=p=>yaml.load(fs.readFileSync(path.join(root,p),'utf8'));
  const j=p=>JSON.parse(fs.readFileSync(path.join(root,p),'utf8'));
  const files=[];
  function collect(rel) {
    const dir=path.join(root,'lean',rel);
    if(!fs.existsSync(dir)) return;
    for(const e of fs.readdirSync(dir,{withFileTypes:true})) {
      if(e.isDirectory()) collect(path.posix.join(rel,e.name));
      else if(e.isFile() && e.name.endsWith('.lean')) files.push(path.posix.join(rel,e.name));
    }
  }
  for(const rel of ['Challenge','Solution','OddSingularVector']) collect(rel);
  if(fs.existsSync(path.join(root,'lean/OddSingularVector.lean'))) files.push('OddSingularVector.lean');
  const book=y('content/book.yaml');
  const bookChapters=[...book.parts.flatMap(part=>part.chapters),...book.appendices];
  return commentPages({bookChapters,concepts:y('content/registry.yaml').concepts,experiments:j('content/sage/experiments/index.json'),cases:j('content/sage/cases/index.json'),papers:y('content/papers.yaml').papers,items:j('lean/docs/formalization.json').items,files,worked:[...j('content/worked/index.json'),...j('computations/exceptional/site/index.json')]});
}
if(process.argv[1] && path.resolve(process.argv[1])===fileURLToPath(import.meta.url)) console.log(JSON.stringify(getCommentPages(),null,2));
