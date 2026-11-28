import { test } from "node:test";
import assert from "node:assert/strict";

let revision = 0;
async function language({ search = "", saved = null, blocked = false } = {}) {
  const writes = [];
  const events = [];
  globalThis.location = { search };
  globalThis.localStorage = {
    getItem() { if (blocked) throw new Error("Storage unavailable"); return saved; },
    setItem(key, value) { writes.push([key, value]); },
  };
  globalThis.document = { documentElement: {}, dispatchEvent(event) { events.push(event.type); } };
  const module = await import(new URL(`../src/i18n.js?test=${++revision}`, import.meta.url));
  return { module, writes, events };
}

test("new visitors default to English even when storage is unavailable", async () => {
  for (const blocked of [false, true]) {
    const { module, writes } = await language({ blocked });
    assert.equal(module.lang, "en");
    module.applyLang();
    assert.equal(document.documentElement.lang, "en");
    assert.deepEqual(writes, []);
  }
});

test("an explicit Chinese address overrides saved English without replacing that choice", async () => {
  const { module, writes } = await language({ search: "?lang=zh", saved: "en" });
  assert.equal(module.lang, "zh");
  assert.equal(module.tr("中文", "English"), "中文");
  module.applyLang();
  assert.equal(document.documentElement.lang, "zh-CN");
  assert.deepEqual(writes, []);
});

test("a saved Chinese choice survives the changed default", async () => {
  const { module } = await language({ saved: "zh" });
  assert.equal(module.lang, "zh");
});

test("an explicit English address overrides saved Chinese", async () => {
  const { module } = await language({ search: "?lang=en", saved: "zh" });
  assert.equal(module.lang, "en");
});

test("unsupported address and saved values fall back safely", async () => {
  assert.equal((await language({ search: "?lang=fr", saved: "zh" })).module.lang, "zh");
  assert.equal((await language({ search: "?lang=fr", saved: "fr" })).module.lang, "en");
});

test("switching language remembers the explicit choice and emits one change event", async () => {
  const { module, writes, events } = await language();
  module.setLang("zh");
  module.setLang("zh");
  module.setLang("fr");
  assert.equal(module.lang, "zh");
  assert.equal(document.documentElement.lang, "zh-CN");
  assert.deepEqual(writes, [["site-lang", "zh"]]);
  assert.deepEqual(events, ["site-lang-change"]);
});
