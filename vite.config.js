import { existsSync, readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

import yaml from "js-yaml";
import { defineConfig } from "vite";

import { getCommentPages, getSkippedCommentPages } from "./scripts/comment-pages.mjs";
import { PAPER_ID, siteIndex } from "./formalization/model.js";

const siteRoot = fileURLToPath(new URL(".", import.meta.url));

/**
 * The formalization pages (`#/lean/...`, formalization/views.js, loaded on demand) show the
 * registry that the Lean project in lean/ exports (lean/docs/formalization.json). The main page
 * embeds, as JSON, what it shows about the formalization outside those pages: the index
 * "concept id → formalization items" (the panel "Lean 形式化" of concept pages; the site keeps it
 * in content/lean-concepts.yaml, since the registry belongs to the Lean project), the inventory of
 * the paper's numbered items with their pages (the tab "Lean 形式化" of the paper reader) and the
 * items for the search. `SITE_FORMALIZATION=` (empty) leaves all of it out, including the tab
 * and the pages (`__FORMALIZATION__` is false, so the pages are not even bundled).
 */
const formalizationData = fileURLToPath(new URL("./lean/docs/formalization.json", import.meta.url));
const paperIndexData = fileURLToPath(new URL("./content/paper-index.json", import.meta.url));
const formalizationEnglish = fileURLToPath(new URL("./content/en/formalization.yaml", import.meta.url));
const leanConceptsData = fileURLToPath(new URL("./content/lean-concepts.yaml", import.meta.url));
const formalizationEnabled = (process.env.SITE_FORMALIZATION ?? "1") !== "" && existsSync(formalizationData);
function formalizationIndex() {
  return {
    name: "formalization-index",
    transformIndexHtml(html) {
      const labels = JSON.parse(readFileSync(paperIndexData, "utf8"))[PAPER_ID]?.labels ?? {};
      const english = existsSync(formalizationEnglish) ? yaml.load(readFileSync(formalizationEnglish, "utf8")) ?? {} : {};
      // The concepts whose page has the section "Lean 里怎么表达" (formalization/views.js), and the
      // items each concept is linked to.
      const leanConcepts = yaml.load(readFileSync(leanConceptsData, "utf8"))?.concepts ?? {};
      const conceptLean = Object.entries(leanConcepts).filter(([, spec]) => spec?.note).map(([id]) => id);
      const index = JSON.stringify({
        ...siteIndex(JSON.parse(readFileSync(formalizationData, "utf8")), labels, english, leanConcepts),
        conceptLean,
      }).replace(/</g, "\\u003c");
      return html.replace("</head>", `<script id="site-formalization" type="application/json">${index}</script></head>`);
    },
  };
}

export default defineConfig({
  root: siteRoot,
  base: "./",
  clearScreen: false,
  plugins: [formalizationEnabled && formalizationIndex(), {
    name: 'comment-page-manifest',
    generateBundle() { this.emitFile({type:'asset',fileName:'comment-pages.json',source:JSON.stringify(getCommentPages(siteRoot),null,2)}); },
  }].filter(Boolean),
  define: {
    // Pages without a discussion thread (generated Lean files; scripts/comment-pages.mjs).
    __COMMENT_SKIP__: JSON.stringify(getSkippedCommentPages(siteRoot)),
    __FORMALIZATION__: JSON.stringify(formalizationEnabled),
  },
  // The Lean project's build directories (lean/.lake) are not part of the site.
  optimizeDeps: {
    entries: ["index.html"],
  },
  server: {
    host: "0.0.0.0",
    port: 10367,
    strictPort: true,
    allowedHosts: true,
    fs: {
      strict: true,
      allow: [siteRoot],
    },
    watch: {
      ignored: ["**/lean/.lake/**", "**/lean/.tools/**"],
    },
  },
  preview: {
    host: "0.0.0.0",
    port: 10367,
    strictPort: true,
    allowedHosts: true,
  },
  build: {
    outDir: "dist",
    emptyOutDir: true,
    target: "es2022",
    chunkSizeWarningLimit: 1200,
  },
});
