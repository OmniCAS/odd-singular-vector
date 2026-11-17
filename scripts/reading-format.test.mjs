import { test } from "node:test";
import assert from "node:assert/strict";
import { renderMarkdown, renderMathText } from "../src/markdown.js";

test("an exact repeated page heading is omitted only in the displayed body", () => {
  const source = "# Example\n\n## Evidence\n\nSaved reading.";
  const rendered = renderMarkdown(source, undefined, { pageTitle: "Example" });
  assert.ok(!rendered.html.includes("<h1>"));
  assert.equal(rendered.headings[0].text, "Evidence");
  assert.match(rendered.html, /Saved reading/);
  assert.match(renderMarkdown(source).html, /<h1>Example<\/h1>/);
  assert.match(renderMarkdown(source, undefined, { pageTitle: "Different" }).html, /<h1>Example<\/h1>/);
});

test("summaries render explicit formulas without creating nested links or executable HTML", () => {
  const html = renderMathText('Saved \\(T_{w_0}^2\\); <img src=x onerror=alert(1)> [link](https://example.test)');
  assert.match(html, /class="katex"/);
  assert.ok(!html.includes("katex-error"));
  assert.ok(!/<(?:p|a|img)\b/.test(html));
  assert.match(html, /&lt;img/);
  assert.equal(renderMathText('Plain "summary" < x'), 'Plain &quot;summary&quot; &lt; x');
});

test("the documented double-dollar formulas render in prose and summaries while code stays literal", () => {
  const rendered=renderMarkdown('Before\n\n$$\\sum_{i=1}^{n} i$$\n\nAfter\n\n`$$literal$$`\n\n```text\n$$code$$\n```').html;
  assert.match(rendered,/class="math-display"/);
  assert.match(rendered,/class="katex"/);
  assert.doesNotMatch(rendered,/katex-error/);
  assert.match(rendered,/<code>\$\$literal\$\$<\/code>/);
  assert.match(rendered,/\$\$code\$\$/);
  assert.match(renderMathText('Saved $$x_{i}$$'),/class="katex"/);
});

test("headings with quotes appear once escaped in the table of contents", () => {
  const { headings } = renderMarkdown('## 2. "Unique" in Corollary 3 & <b>\n\ntext');
  assert.equal(headings[0].text, '2. "Unique" in Corollary 3 & <b>');
});
