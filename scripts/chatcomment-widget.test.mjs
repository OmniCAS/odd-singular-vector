import test from 'node:test';
import assert from 'node:assert/strict';
import {mount, createRequest} from '../src/vendor/chatcomment/widget.js';
import {messages, createLocale, normalizeLocale} from '../src/vendor/chatcomment/locale.js';
import {installDOM} from './chatcomment-test-dom.mjs';

const response = (body, status = 200) => ({ok: status < 400, status, json: async () => body});
async function fixture({locale, error, comments = true, csrf = false} = {}) {
  const root = installDOM(), calls = [];
  const raw = '<p>用户原文 <b>unchanged</b></p>';
  globalThis.fetch = async (url, init) => {
    calls.push({url, init});
    if (url === '/session') return response({}, 401);
    if (url.endsWith('/config')) return response({auth: csrf ? {scoped: true, session_endpoint: '/session'} : {}, can_manage: false,
      settings: {fields: {nickname: 'required', email: 'optional', website: 'hidden'}, max_content_length: 0, allow_anonymous: true, moderation: true}});
    if (url.includes('/comments?')) return error ? response({error}, 403) : response({comments: comments ? [{id: 'aabbccdd0011', nickname: '原名 Alice', created_at: '2026-01-01T00:00:00Z', likes: 2, rendered_html: raw}] : [], next_cursor: null});
    if (url.endsWith('/preview')) return response({html: '<p>Preview 原文</p>'});
    if (url.endsWith('/like')) return response({likes: 3});
    if (url.endsWith('/comments')) return response({status: 'pending'});
    throw Error('Unexpected request: ' + url);
  };
  const handle = await mount({target: root, api: 'https://comments.example.test', site: 'research', page: '/chapter', locale});
  return {root, calls, handle, raw, form: root.querySelector('form')};
}

test('both dictionaries cover every real key and unsupported locale defaults to English', () => {
  assert.deepEqual(Object.keys(messages.en).sort(), Object.keys(messages.zh).sort());
  assert.equal(normalizeLocale('fr'), 'en'); assert.equal(normalizeLocale('zh-CN'), 'zh');
  for (const language of ['en', 'zh']) {
    const ui = createLocale(language);
    for (const key of Object.keys(messages.en)) assert.equal(typeof ui.t(key, {name: 'nickname', id: 'abc', count: 3, required: true}), 'string', key);
  }
});

test('real mount defaults to English, exposes refresh, and uses a local stylesheet', async () => {
  const {root, calls, handle} = await fixture();
  assert.equal(root.querySelector('.cc-title').textContent, 'Leave a thought');
  assert.equal(root.querySelector('textarea').getAttribute('placeholder'), 'Write a comment…');
  assert.equal(typeof handle.refresh, 'function'); assert.equal(typeof handle.setLocale, 'function');
  assert.equal(calls.length, 2);
  assert.ok(root.children[0].href.endsWith('/src/vendor/chatcomment/widget.css'));
  assert.ok(!root.children[0].href.startsWith('https://comments.example.test'));
  assert.equal(root.querySelector('textarea').getAttribute('maxlength'), null);
});

test('setLocale preserves actual form identity, drafts, cursor, reply, preview, likes and user HTML without requests', async () => {
  const {root, calls, handle, raw, form} = await fixture();
  const text = form.elements.content, name = form.elements.nickname;
  text.value = '草稿 draft **text**'; text.selectionStart = 3; text.selectionEnd = 5; name.value = 'Visitor 原名';
  const actions = root.querySelector('.cc-item-actions'); actions.children[0].onclick();
  await root.querySelector('.cc-preview-button').onclick(); await actions.children[1].onclick();
  const before = calls.length, preview = root.querySelector('.cc-preview'), content = root.querySelector('.cc-content');
  handle.setLocale('zh');
  assert.equal(root.querySelector('.cc-title').textContent, '留下想法');
  assert.equal(root.querySelector('form'), form); assert.equal(form.elements.content, text);
  assert.equal(text.value, '草稿 draft **text**'); assert.equal(name.value, 'Visitor 原名');
  assert.equal(text.selectionStart, 3); assert.equal(text.selectionEnd, 5); assert.equal(document.activeElement, text);
  assert.equal(content.innerHTML, raw); assert.equal(preview.innerHTML, '<p>Preview 原文</p>'); assert.equal(preview.hidden, false);
  assert.match(root.querySelector('.cc-replying').textContent, /原名 Alice/); assert.equal(root.querySelector('.cc-replying').hidden, false);
  assert.equal(actions.children[1].textContent, '赞 3');
  handle.setLocale('en'); handle.setLocale('en');
  assert.equal(actions.children[1].textContent, 'Like 3'); assert.equal(calls.length, before);
  assert.equal(content.innerHTML, raw); assert.equal(form.elements.content.value, '草稿 draft **text**');
});

test('unknown server error details remain safe text after a localized generic error', async () => {
  const detail = '<img src=x onerror=alert(1)>未知错误';
  const {root, calls, handle} = await fixture({error: detail});
  const status = root.querySelector('.cc-status');
  assert.match(status.textContent, /could not be completed/); assert.ok(status.textContent.includes(detail));
  assert.equal(status.children.length, 0); const count = calls.length;
  handle.setLocale('zh'); assert.match(status.textContent, /请求未能完成/); assert.ok(status.textContent.includes(detail));
  assert.equal(status.children.length, 0); assert.equal(calls.length, count);
});

test('empty, field, policy and sign-in UI follows locale without changing inputs or request count', async () => {
  const {root, form, calls, handle} = await fixture({comments: false, csrf: true});
  form.elements.content.value = 'unchanged draft';
  assert.match(root.querySelector('.cc-empty').textContent, /No comments/);
  assert.match(root.querySelector('.cc-fields').textContent, /Name \(Required\)/);
  await root.querySelector('.cc-preview-button').onclick();
  assert.match(root.querySelector('.cc-status').textContent, /sign in/);
  const count = calls.length; handle.setLocale('zh');
  assert.match(root.querySelector('.cc-empty').textContent, /还没有留言/);
  assert.match(root.querySelector('.cc-fields').textContent, /昵称（必填）/);
  assert.match(root.querySelector('.cc-note').textContent, /审核/);
  assert.match(root.querySelector('.cc-status').textContent, /登录/);
  assert.equal(form.elements.content.value, 'unchanged draft'); assert.equal(calls.length, count);
});

test('request method, body, credentials, headers and mutable CSRF endpoint retain upstream contract', async () => {
  const calls = [], options = {};
  const request = createRequest('https://comments.example.test', options, async (url, init) => {
    calls.push({url, init}); return response(url === '/session' ? {csrf_token: 'fixture-token'} : {ok: true});
  });
  await request('/api/sites/research/config');
  assert.deepEqual(calls[0].init, {method: 'GET', headers: {'X-ChatComment-Request': '1'}, credentials: 'same-origin', body: undefined});
  options.csrfEndpoint = '/session'; const payload = {page: '/chapter', content: 'original text', parent_id: 'aabbccdd'};
  await request('/api/sites/research/comments', payload);
  assert.deepEqual(calls[1], {url: '/session', init: {credentials: 'same-origin'}});
  assert.deepEqual(calls[2], {url: 'https://comments.example.test/api/sites/research/comments', init: {method: 'POST',
    headers: {'X-ChatComment-Request': '1', 'Content-Type': 'application/json', 'X-CSRF-Token': 'fixture-token'}, credentials: 'same-origin', body: JSON.stringify(payload)}});
});
