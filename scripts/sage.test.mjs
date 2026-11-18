// Tests of src/sage-format.js (plain names of the SageMath data turned into TeX) and of how the
// Markdown renderer treats links to experiments.
import assert from "node:assert/strict";
import test from "node:test";

import { algebraTeX, caseId, ospShape, paperWordTeX, polyTeX, rootTeX, splitCase, weightTeX } from "../src/sage-format.js";
import { renderMarkdown } from "../src/markdown.js";

test("roots, algebras and equations become TeX", () => {
  assert.equal(rootTeX("d1+e2"), "\\delta_{1}+\\epsilon_{2}");
  assert.equal(rootTeX("e1-d"), "\\epsilon_{1}-\\delta");
  assert.equal(rootTeX("-e3-e2"), "-\\epsilon_{3}-\\epsilon_{2}");
  assert.equal(algebraTeX("osp(14|2)"), "\\mathfrak{osp}(14|2)");
  assert.equal(algebraTeX("gl(2|3)"), "\\mathfrak{gl}(2|3)");
  assert.equal(polyTeX("a1 = -b3 + 2"), "a_{1} = -b_{3} + 2");
  assert.equal(paperWordTeX("e3-e2 -e3-e2 e1-d"), "e_{\\epsilon_{3}-\\epsilon_{2}} e_{-\\epsilon_{3}-\\epsilon_{2}} e_{\\epsilon_{1}-\\delta}");
});

test("cases: ids, parts and shapes", () => {
  assert.equal(caseId("osp(6|2)", "d1+e1"), "osp6-2-d1pe1");
  assert.equal(caseId("osp(8|4)", "d2-e2"), "osp8-4-d2me2");
  assert.deepEqual(splitCase("osp(13|2):d1+e4"), { algebra: "osp(13|2)", beta: "d1+e4" });
  assert.deepEqual(ospShape("osp(9|6)"), { M: 9, N: 3 });
  assert.equal(ospShape("gl(2|2)"), null);
  assert.equal(weightTeX(["-2", "2", "1", "0"], 1), "(-2\\mid 2,1,0)");
});

test("links to experiments stay plain unless the renderer is told about experiments", () => {
  const concepts = id => (id === "conjecture-8" ? { title: "Conjecture 8", summary: "s" } : null);
  const plain = renderMarkdown("[x](#/exp/fbeta-coefficient)", concepts).html;
  assert.match(plain, /<a href="#\/exp\/fbeta-coefficient">x<\/a>/);
  assert.doesNotMatch(plain, /missing/);
  // A concept with the same id as an experiment does not capture the experiment link.
  assert.doesNotMatch(renderMarkdown("[x](#/exp/conjecture-8)", concepts).html, /wiki/);
  const known = renderMarkdown("[x](#/exp/fbeta-coefficient)", concepts, { experiment: id => (id === "fbeta-coefficient" ? { summary: "C1" } : null) }).html;
  assert.match(known, /class="wiki exp" data-id="fbeta-coefficient"/);
  assert.match(renderMarkdown("[[conjecture-8]]", concepts).html, /class="wiki" data-id="conjecture-8"/);
});
