// Plain names of the SageMath data (content/sage/) turned into TeX. The data give TeX for most
// fields; a few fields are plain text in the notation of the repository SingularVector.sage:
// roots "d1+e1" (δ_1+ε_1; "d" without an index is the δ of osp(M|2)), algebras "osp(6|2)",
// equations "a1 = b1 + 4", words of the paper's root vectors "e3-e2 -e3-e2 e1-d" (Example 10),
// cases "osp(6|2):d1+e1". No DOM, no Vite: scripts/check-sage.mjs and the tests use it too.

/** "d1+e2" → "\delta_{1}+\epsilon_{2}" (also "-e3-e2", "e1-d", "2d1"). */
export function rootTeX(plain) {
  return String(plain)
    .replace(/d(\d+)?/g, (_, n) => (n ? `\\delta_{${n}}` : "\\delta"))
    .replace(/e(\d+)/g, (_, n) => `\\epsilon_{${n}}`);
}

/** "osp(6|2)" → "\mathfrak{osp}(6|2)", "gl(2|3)" → "\mathfrak{gl}(2|3)". */
export function algebraTeX(plain) {
  return String(plain).replace(/^(osp|gl)\(/, (_, name) => `\\mathfrak{${name}}(`);
}

/** "a1 = -b3 + 2" → "a_{1} = -b_{3} + 2" (variables a_i, b_k). */
export function polyTeX(plain) {
  return String(plain).replace(/\b([ab])(\d+)\b/g, "$1_{$2}").replace(/\*/g, " ");
}

/** A word in the paper's root vectors, "e3-e2 -e3-e2 e1-d" → "e_{\epsilon_{3}-\epsilon_{2}} …". */
export function paperWordTeX(plain) {
  return String(plain).trim().split(/\s+/).map(letter => `e_{${rootTeX(letter)}}`).join(" ");
}

/** "osp(13|2):d1+e1" → { algebra: "osp(13|2)", beta: "d1+e1" }. */
export function splitCase(plain) {
  const [algebra, beta] = String(plain).split(":");
  return { algebra, beta };
}

/** The id of a case file: ("osp(6|2)", "d1+e1") → "osp6-2-d1pe1". */
export function caseId(algebra, beta) {
  const [, name, M, N] = /^(\w+)\((\d+)\|(\d+)\)$/.exec(algebra) ?? [];
  return name ? `${name}${M}-${N}-${String(beta).replace(/\+/g, "p").replace(/-/g, "m")}` : null;
}

/** The numbers (M, 2N) of "osp(M|2N)". */
export function ospShape(algebra) {
  const [, M, N2] = /^osp\((\d+)\|(\d+)\)$/.exec(algebra) ?? [];
  return M ? { M: Number(M), N: Number(N2) / 2 } : null;
}

/** ρ as "(a_N, …, a_1 \mid b_1, …)": the first N coordinates are those of the δ's. */
export function weightTeX(coordinates, N) {
  const list = coordinates.map(String);
  return `(${list.slice(0, N).join(",") || "\\,"}\\mid ${list.slice(N).join(",") || "\\,"})`;
}
