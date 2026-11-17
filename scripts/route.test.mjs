import { test } from "node:test";
import assert from "node:assert/strict";
import { parseHash } from "../src/route.js";

test("search and topic values preserve mathematical symbols and URL delimiters exactly once", () => {
  for (const value of ["Verma & Kac + ?", "gl(2|1) / δ₂ − ε₁ = 100%", "%26", "x?y?z", "#section"]) {
    for (const field of ["q", "topic"]) {
      const route = parseHash(`#/list?${new URLSearchParams({ [field]: value, scope: "project" })}`);
      assert.equal(route.params.get(field), value);
      assert.equal(route.params.get("scope"), "project");
    }
  }
  assert.equal(parseHash("#/continue?topic=What?Why?").params.get("topic"), "What?Why?");
});

test("reading routes keep exact source keys and malformed fragments do not stop rendering", () => {
  const source = "note-source:id:9:topic-example:1";
  const route = parseHash(`#/c/topic-example?paper=document-id&source=${encodeURIComponent(source)}`);
  assert.equal(route.arg, "topic-example");
  assert.equal(route.params.get("source"), source);
  assert.equal(parseHash("#/c/%E0%A4").arg, "%E0%A4");
  assert.equal(parseHash("").name, "home");
});

test("nested routes keep every path segment", () => {
  const route = parseHash(`#/lean/src/${encodeURIComponent("OddSingularVector/Defs/GL.lean")}?L=12`);
  assert.equal(route.name, "lean");
  assert.equal(route.arg, "src");
  assert.deepEqual(route.rest, ["src", "OddSingularVector/Defs/GL.lean"]);
  assert.equal(route.params.get("L"), "12");
  assert.deepEqual(parseHash("#/lean").rest, []);
});
