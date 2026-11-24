import { commentPage, commentConfig } from './comment-routing.js';

export function createCommentController({host,config,load,shell,skip=new Set()}) {
  let generation=0,lastKey=null;
  async function render(hash,language='zh') {
    const page=commentPage(hash);
    if(!config || !page || skip.has(page)) { generation++;lastKey=null;host.hidden=true;host.replaceChildren();return; }
    const key=page+'|'+language;
    if(key===lastKey) return;
    lastKey=key;
    const mine=++generation;
    const ui=shell(page,language,()=>{lastKey=null;return render(hash,language);});
    host.replaceChildren(ui.element);host.hidden=false;
    try {
      const widget=await load(config.api);
      if(mine!==generation) return;
      await widget.mount({target:ui.target,api:config.api,site:config.site,page});
    } catch(error) { if(mine===generation) ui.fail(error); }
  }
  return render;
}
let loading=null;
function loadWidget(api) {
  if(loading) return loading;
  loading=new Promise((resolve,reject)=>{
    const script=document.createElement('script');script.src=api+'/widget.js';script.async=true;
    script.onload=()=>window.ChatComment?.mount?resolve(window.ChatComment):reject(Error('ChatComment unavailable'));
    script.onerror=()=>{script.remove();reject(Error('ChatComment unavailable'));};
    document.head.append(script);
  }).catch(error=>{loading=null;throw error;});
  return loading;
}
function createShell(page,language,retry) {
  const en=language==='en';
  const element=document.createElement('section');element.className='site-discussion';
  const title=document.createElement('h2');title.textContent=en?'Comments & discussion':'留言与讨论';
  const note=document.createElement('p');note.className='discussion-note';
  note.textContent=en?'This page has its own discussion. Comments are public and saved on the server; email is not public.':'每个页面有独立的讨论。留言公开并保存在服务器；邮箱不会公开。';
  const target=document.createElement('div');target.dataset.commentPage=page;
  const status=document.createElement('p');status.setAttribute('role','status');status.className='discussion-note';
  const button=document.createElement('button');button.type='button';button.hidden=true;button.textContent=en?'Retry loading comments':'重试加载留言';button.addEventListener('click',retry);
  element.append(title,note,target,status,button);
  return {element,target,fail(){status.textContent=en?'Comments could not be loaded. The article is still available.':'留言暂时无法加载，不影响正文阅读。';button.hidden=false;}};
}
export function interceptCommentAnchor(event,host) {
  const link=event.target.closest?.('a[href^="#cc-"]');
  const id=link?.getAttribute('href')?.slice(1);
  if(event.button!==0 || !/^cc-[a-f0-9]+$/.test(id || '')) return false;
  const target=host.ownerDocument.getElementById(id);
  if(!target || !host.contains(target)) return false;
  event.preventDefault();target.scrollIntoView({behavior:'smooth',block:'center'});return true;
}
export function setupComments({host,api,site,skip=[]}) {
  if(!host) return ()=>{};
  host.addEventListener('click',event=>interceptCommentAnchor(event,host));
  const config=commentConfig(api,site);
  const jump=document.querySelector('#comments-jump');
  if(jump) {jump.hidden=!config;jump.addEventListener('click',()=>host.scrollIntoView({behavior:'smooth',block:'start'}));}
  return createCommentController({host,config,load:loadWidget,shell:createShell,skip:new Set(skip)});
}
