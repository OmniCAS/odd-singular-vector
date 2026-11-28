// A small DOM fixture for the widget's browser-independent behavior tests.
// It parses the actual template; it does not provide an alternate widget implementation.
export function installDOM() {
  class Text {
    constructor(text) { this.nodeType = 3; this.textContent = text; }
  }
  class Element {
    constructor(tag) {
      this.nodeType = 1; this.tagName = tag.toLowerCase(); this.childNodes = [];
      this.attributes = {}; this.listeners = new Map(); this.value = '';
      this.selectionStart = 0; this.selectionEnd = 0; this.validity = {valid: true};
      this.classList = {add: value => { this.className = (this.className + ' ' + value).trim(); }};
    }
    append(...nodes) {
      for (let node of nodes) { if (typeof node === 'string') node = new Text(node); node.parentNode = this; this.childNodes.push(node); }
    }
    replaceChildren(...nodes) { this.childNodes = []; this._html = null; this.append(...nodes); }
    get children() { return this.childNodes.filter(node => node.nodeType === 1); }
    set textContent(value) { this._html = null; this.childNodes = [new Text(String(value))]; }
    get textContent() { return this.childNodes.map(node => node.textContent).join(''); }
    set innerHTML(html) {
      this._html = html; this.childNodes = []; const stack = [this];
      for (const token of html.match(/<\/?[^>]+>|[^<]+/g) || []) {
        if (token.startsWith('</')) { stack.pop(); continue; }
        if (!token.startsWith('<')) { stack.at(-1).append(new Text(token)); continue; }
        const match = token.match(/^<([a-z0-9-]+)([^>]*)>/i); if (!match) continue;
        const child = new Element(match[1]);
        for (const attr of match[2].matchAll(/([a-zA-Z0-9-]+)(?:="([^"]*)")?/g)) child.setAttribute(attr[1], attr[2] ?? '');
        stack.at(-1).append(child);
        if (!['input', 'link', 'br', 'img', 'meta'].includes(child.tagName)) stack.push(child);
      }
    }
    get innerHTML() { return this._html ?? this.textContent; }
    setAttribute(key, value) { this.attributes[key] = String(value); if (key === 'hidden') this.hidden = true; }
    getAttribute(key) { return this.attributes[key] ?? null; }
    removeAttribute(key) { delete this.attributes[key]; }
    get className() { return this.attributes.class || ''; }
    set className(value) { this.attributes.class = value; }
    get name() { return this.attributes.name || ''; }
    set name(value) { this.attributes.name = value; }
    get type() { return this.attributes.type || ''; }
    set type(value) { this.attributes.type = value; }
    querySelectorAll(selector) {
      const match = node => {
        const pattern = selector.match(/^([a-z0-9-]+)?(?:\.([a-z0-9-]+))?(?:\[([a-z0-9-]+)=["']?([^"'\]]+)["']?\])?$/i);
        if (!pattern) throw Error('Unsupported fixture selector: ' + selector);
        return (!pattern[1] || node.tagName === pattern[1]) &&
          (!pattern[2] || node.className.split(/\s+/).includes(pattern[2])) &&
          (!pattern[3] || node.getAttribute(pattern[3]) === pattern[4]);
      };
      const result = [];
      const visit = node => { for (const child of node.children) { if (match(child)) result.push(child); visit(child); }};
      visit(this); return result;
    }
    querySelector(selector) { return this.querySelectorAll(selector)[0] || null; }
    addEventListener(type, callback) { const values = this.listeners.get(type) || []; values.push(callback); this.listeners.set(type, values); }
    async emit(type) { for (const callback of this.listeners.get(type) || []) await callback({preventDefault() {}}); }
    focus() { document.activeElement = this; }
    setRangeText(text, start, end) { this.value = this.value.slice(0, start) + text + this.value.slice(end); }
    get elements() {
      return new Proxy({}, {get: (_, name) => [...this.querySelectorAll('input'), ...this.querySelectorAll('textarea')].find(node => node.name === name)});
    }
  }
  const root = new Element('div');
  globalThis.document = {createElement: tag => new Element(tag), querySelector: selector => root.querySelector(selector), activeElement: null};
  globalThis.location = {pathname: '/fallback'};
  globalThis.FormData = class {
    constructor(form) { this.entries = [...form.querySelectorAll('input'), ...form.querySelectorAll('textarea')].filter(node => node.name).map(node => [node.name, node.value]); }
    [Symbol.iterator]() { return this.entries[Symbol.iterator](); }
  };
  return root;
}
