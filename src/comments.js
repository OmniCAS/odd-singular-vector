import {mount as mountWidget} from './vendor/chatcomment/widget.js';
import { commentPage, commentConfig } from './comment-routing.js';

export function createCommentController({host,config,load,shell,skip=new Set()}) {
  let generation=0,active=null;
  async function render(hash,language='en') {
    const page=commentPage(hash),locale=language==='zh'?'zh':'en';
    if(!config || !page || skip.has(page)) { generation++;active=null;host.hidden=true;host.replaceChildren();return; }
    if(active?.page===page) {
      if(active.locale!==locale) {
        active.locale=locale;
        active.ui.setLocale?.(locale);
        active.handle?.setLocale?.(locale);
      }
      return active.pending;
    }
    const mine=++generation;
    const state={page,locale,ui:null,handle:null,pending:null};
    active=state;
    state.ui=shell(page,locale,()=>{
      if(active!==state) return;
      active=null;
      return render(hash,state.locale);
    });
    host.replaceChildren(state.ui.element);host.hidden=false;
    state.pending=(async()=>{
      try {
        const widget=await load(config.api);
        if(mine!==generation || active!==state) return;
        state.handle=await widget.mount({target:state.ui.target,api:config.api,site:config.site,page,locale:state.locale});
        if(mine===generation && active===state) state.handle?.setLocale?.(state.locale);
      } catch(error) { if(mine===generation && active===state) state.ui.fail(error); }
    })();
    return state.pending;
  }
  return render;
}
async function loadWidget() { return {mount:mountWidget}; }
function createShell(page,language,retry) {
  let locale=language,failed=false;
  const element=document.createElement('section');element.className='site-discussion';
  const title=document.createElement('h2');
  const note=document.createElement('p');note.className='discussion-note';
  const target=document.createElement('div');target.dataset.commentPage=page;
  const status=document.createElement('p');status.setAttribute('role','status');status.className='discussion-note';
  const button=document.createElement('button');button.type='button';button.hidden=true;button.addEventListener('click',retry);
  function setLocale(next) {
    locale=next==='zh'?'zh':'en';
    const en=locale==='en';
    title.textContent=en?'Comments & discussion':'留言与讨论';
    note.textContent=en?'This page has its own discussion. Comments are public and saved on the server; email is not public.':'每个页面有独立的讨论。留言公开并保存在服务器；邮箱不会公开。';
    button.textContent=en?'Retry loading comments':'重试加载留言';
    status.textContent=failed?(en?'Comments could not be loaded. The article is still available.':'留言暂时无法加载，不影响正文阅读。'):'';
  }
  setLocale(locale);
  element.append(title,note,target,status,button);
  return {element,target,setLocale,fail(){failed=true;setLocale(locale);button.hidden=false;}};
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
  const render=createCommentController({host,config,load:loadWidget,shell:createShell,skip:new Set(skip)});
  return (hash,language='en')=>{
    host.setAttribute('aria-label',language==='zh'?'留言与讨论':'Comments & discussion');
    if(jump) jump.title=language==='zh'?'留言':'Comments';
    return render(hash,language);
  };
}
