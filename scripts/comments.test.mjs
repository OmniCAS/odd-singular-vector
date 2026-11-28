import test from 'node:test';
import assert from 'node:assert/strict';
import { commentPage, commentPages, commentConfig } from '../src/comment-routing.js';
import { createCommentController, interceptCommentAnchor } from '../src/comments.js';

test('encoded Lean source filenames use the same canonical discussion as nested paths',()=>{
  assert.equal(commentPage('#/lean/src/LusztigBound%2FDefs%2FHecke.lean?L=17'),'/lean/src/LusztigBound/Defs/Hecke.lean');
});
test('reply parent anchors scroll inside comments without changing the SPA route',()=>{
  let prevented=false,scrolled=false;
  const target={scrollIntoView(){scrolled=true;}};
  const link={getAttribute(){return '#cc-ab12';}};
  const host={ownerDocument:{getElementById(){return target;}},contains:e=>e===target};
  const event={button:0,target:{closest(){return link;}},preventDefault(){prevented=true;}};
  assert.equal(interceptCommentAnchor(event,host),true);assert.ok(prevented);assert.ok(scrolled);
});

test('book introduction and chapter routes keep independent stable discussions',()=>{
  assert.equal(commentPage('#/book'),'/book');
  assert.equal(commentPage('#/book/coxeter-groups?lang=en'),'/book/coxeter-groups');
  const pages=commentPages({bookChapters:[{id:'coxeter-groups'},{id:'a-function-conjecture',guide:'paper-guide'},{id:'tools'}]});
  assert.ok(pages.includes('/book'));assert.ok(pages.includes('/book/coxeter-groups'));assert.ok(pages.includes('/book/tools'));
  assert.ok(pages.includes('/paper-guide'));assert.ok(!pages.includes('/book/a-function-conjecture'));
});

test('thread keys ignore filters, language and paper positions but preserve route identity', () => {
  assert.equal(commentPage('#/'), '/');
  assert.equal(commentPage(''), '/');
  assert.equal(commentPage('#/c/coxeter-system?lang=en'), '/c/coxeter-system');
  assert.equal(commentPage('#/paper/chen-hu-v10?p=12&side=lean'), '/paper/chen-hu-v10');
  assert.equal(commentPage('#/lean/src/LusztigBound/Defs/Hecke.lean?L=17'), '/lean/src/LusztigBound/Defs/Hecke.lean');
  assert.equal(commentPage('#/list?q=hello'), '/list');
  assert.notEqual(commentPage('#/c/a'), commentPage('#/c/b'));
});
test('invalid or unknown hashes never create public threads', () => {
  for (const hash of ['#cc-123','#/unknown','#/c/../private','#/c/a%2fb','#/c/%xx','#/c/%252f','#//host/path','#/c/a/extra','#/lean/src/../x','#/c/a\\b']) assert.equal(commentPage(hash), null, hash);
});
test('config is optional, HTTPS-only and contains no credentials', () => {
  assert.equal(commentConfig('', 'site'), null);
  assert.deepEqual(commentConfig('https://comments.example.test/','research'), {api:'https://comments.example.test',site:'research'});
  for (const api of ['http://example.test','javascript:alert(1)','https://u:p@example.test','https://example.test/?token=x','https://example.test/x','https://example.test/#x']) assert.equal(commentConfig(api,'site'),null);
  assert.equal(commentConfig('https://example.test','bad/id'),null);
});
test('manifest enumerates stable public threads deterministically without duplicates', () => {
  const pages=commentPages({concepts:[{id:'c'},{id:'c'}],experiments:[{id:'e'}],cases:[{id:'a2'}],papers:[{id:'p'}],items:[{id:'theorem'}],files:['LusztigBound/Defs/Hecke.lean']});
  for (const p of ['/','/c/c','/exp/e','/case/a2','/paper/p','/lean/item/theorem','/lean/src/LusztigBound/Defs/Hecke.lean','/errata']) assert.ok(pages.includes(p),p);
  assert.equal(pages.length,new Set(pages).size);
  assert.deepEqual(pages,[...pages].sort());
});
function fixture(loader) {
  const host={hidden:true,children:[],replaceChildren(x){this.children=x?[x]:[];}};
  const shells=[];const mounted=[];const localeChanges=[];
  const render=createCommentController({host,config:{api:'https://comments.example.test',site:'research'},load:loader||(async()=>({mount:async x=>{mounted.push(x);return {setLocale:locale=>localeChanges.push(locale)};}})),shell:(page,language,retry)=>{const s={element:{page},target:{page},language,failure:null,setLocale(locale){s.language=locale;},fail(e){s.failure=e;},retry};shells.push(s);return s;}});
  return {host,shells,mounted,localeChanges,render};
}
test('same thread survives query changes; a different route gets a distinct mount',async()=>{
  const f=fixture();await f.render('#/c/a?lang=zh','zh');await f.render('#/c/a?p=2','zh');assert.equal(f.mounted.length,1);await f.render('#/c/b','zh');assert.equal(f.mounted.length,2);assert.equal(f.mounted[1].page,'/c/b');
});
test('a delayed script load cannot mount an abandoned route',async()=>{
  let finish;const gate=new Promise(r=>{finish=r;});const f=fixture(async()=>{await gate;return {mount:async x=>f.mounted.push(x)};});
  const first=f.render('#/c/a','zh');const second=f.render('#/c/b','zh');finish();await Promise.all([first,second]);assert.deepEqual(f.mounted.map(x=>x.page),['/c/b']);
});
test('failed load shows a retry and can recover without duplicate mounts',async()=>{
  let calls=0;const f=fixture(async()=>{if(++calls===1)throw Error('offline');return {mount:async x=>f.mounted.push(x)};});await f.render('#/','zh');assert.ok(f.shells[0].failure);await f.shells[0].retry();assert.equal(f.mounted.length,1);
});
test('disabled configuration and invalid routes never load the widget',async()=>{
  const host={replaceChildren(){},hidden:false};let n=0;const r=createCommentController({host,config:null,load:async()=>{n++;}});await r('#/','zh');assert.equal(n,0);assert.equal(host.hidden,true);
  const f=fixture();await f.render('#/unknown','zh');assert.equal(f.mounted.length,0);assert.equal(f.host.hidden,true);
});

test('pages without a thread (generated Lean files) never load the widget',async()=>{
  const host={replaceChildren(){},hidden:false};let n=0;
  const r=createCommentController({host,config:{api:'https://comments.example.test',site:'research'},load:async()=>{n++;return {mount:async()=>{}};},shell:()=>({element:{},target:{},fail(){}}),skip:new Set(['/lean/src/OddSingularVector/F4/CertR0.lean'])});
  await r('#/lean/src/OddSingularVector%2FF4%2FCertR0.lean?L=3','zh');assert.equal(n,0);assert.equal(host.hidden,true);
  await r('#/lean/src/Challenge/F4.lean','zh');assert.equal(n,1);assert.equal(host.hidden,false);
});
test('computation and errata routes do not fork on reading positions',()=>{
  assert.equal(commentPage('#/computations?at=small-case'),'/computations');
  assert.equal(commentPage('#/errata?lang=en'),'/errata');
  assert.equal(commentPage('#/sharp-guide'),null);
});

test('comments default to English and pass the active locale without changing API identity',async()=>{
  const f=fixture();await f.render('#/');
  assert.equal(f.mounted[0].locale,'en');
  assert.equal(f.mounted[0].api,'https://comments.example.test');
  assert.equal(f.mounted[0].site,'research');
});
test('language changes retain the same discussion target and draft without remounting',async()=>{
  const f=fixture();await f.render('#/c/a','en');
  const element=f.host.children[0],target=f.shells[0].target;
  target.draft='An unfinished comment';
  await f.render('#/c/a?lang=zh','zh');
  assert.equal(f.mounted.length,1);assert.equal(f.shells.length,1);
  assert.equal(f.host.children[0],element);assert.equal(f.shells[0].target,target);
  assert.equal(target.draft,'An unfinished comment');assert.equal(f.shells[0].language,'zh');
  assert.deepEqual(f.localeChanges,['en','zh']);
});
test('a language change during loading mounts once with the latest locale',async()=>{
  let finish;const gate=new Promise(resolve=>{finish=resolve;});
  const f=fixture(async()=>{await gate;return {mount:async options=>{f.mounted.push(options);return {setLocale:locale=>f.localeChanges.push(locale)};}};});
  const first=f.render('#/c/a','en'),changed=f.render('#/c/a','zh');
  finish();await Promise.all([first,changed]);
  assert.equal(f.mounted.length,1);assert.equal(f.mounted[0].locale,'zh');
  assert.equal(f.shells[0].language,'zh');assert.deepEqual(f.localeChanges,['zh']);
});
test('a language change while mounting is applied after the handle becomes ready',async()=>{
  let start,finish;const started=new Promise(resolve=>{start=resolve;}),gate=new Promise(resolve=>{finish=resolve;});
  const f=fixture(async()=>({mount:async options=>{f.mounted.push(options);start();await gate;return {setLocale:locale=>f.localeChanges.push(locale)};}}));
  const first=f.render('#/c/a','en');await started;
  const changed=f.render('#/c/a','zh');finish();await Promise.all([first,changed]);
  assert.equal(f.mounted.length,1);assert.equal(f.mounted[0].locale,'en');
  assert.equal(f.shells[0].language,'zh');assert.deepEqual(f.localeChanges,['zh']);
});
test('a failed mount retries in the most recently selected language',async()=>{
  let calls=0;
  const f=fixture(async()=>{if(++calls===1)throw Error('offline');return {mount:async options=>{f.mounted.push(options);}};});
  await f.render('#/','en');await f.render('#/','zh');await f.shells[0].retry();
  assert.equal(f.mounted.length,1);assert.equal(f.mounted[0].locale,'zh');
  assert.equal(f.shells[1].language,'zh');
});
