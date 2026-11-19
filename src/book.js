// The book: the reading part of the site ("正文"). content/book.yaml lists its parts, chapters and
// sections; everything else is generated here: the reading order, the numbers ("12.4"), the
// previous and next page, the breadcrumbs and the table of contents in the left column.
//
// A page of the book is one of
//   - the introduction (#/book),
//   - a chapter: its guide when it has one (#/paper-guide, #/computations, …), otherwise #/book/<id>,
//   - a section: a concept page (#/c/<id>).
import yaml from "js-yaml";

import bookSource from "../content/book.yaml?raw";
import { byId } from "./data.js";
import { lang, tr } from "./i18n.js";
import { escapeHTML, renderMathText } from "./markdown.js";

const book = yaml.load(bookSource);
const text = value => (value && typeof value === "object" ? (lang === "en" ? value.en ?? value.zh : value.zh) : String(value ?? ""));
const ROMAN = ["I", "II", "III", "IV", "V", "VI", "VII", "VIII", "IX", "X"];
const CHINESE = ["一", "二", "三", "四", "五", "六", "七", "八", "九", "十"];

/** Parts with their chapters; the appendices form a last part. */
export const parts = [
  ...book.parts.map((part, index) => ({
    id: part.id,
    appendix: false,
    get label() { return tr(`第${CHINESE[index]}部分`, `Part ${ROMAN[index]}`); },
    get title() { return text(part.title); },
    chapters: part.chapters,
  })),
  {
    id: "appendices",
    appendix: true,
    get label() { return ""; },
    get title() { return tr("附录", "Appendices"); },
    chapters: book.appendices,
  },
];

export const chapters = [];
let chapterCount = 0, appendixCount = 0;
for (const part of parts) {
  for (const raw of part.chapters) {
    const number = part.appendix ? String.fromCharCode(65 + appendixCount++) : String(++chapterCount);
    chapters.push({
      id: raw.id,
      part,
      number,
      appendix: part.appendix,
      guide: raw.guide ?? null,
      sections: raw.sections ?? [],
      get title() { return text(raw.title); },
      get intro() { return text(raw.intro); },
      href: raw.guide ? `#/${raw.guide}` : `#/book/${raw.id}`,
      /** "第 5 章" / "Chapter 5" / "附录 B" / "Appendix B". */
      get label() { return part.appendix ? tr(`附录 ${number}`, `Appendix ${number}`) : tr(`第 ${number} 章`, `Chapter ${number}`); },
    });
  }
}

/** The pages in reading order. */
export const pages = [{ kind: "intro", key: "intro", href: "#/book", number: "", get title() { return text(book.intro.title); } }];
for (const chapter of chapters) {
  pages.push({ kind: "chapter", key: chapter.id, href: chapter.href, number: chapter.number, chapter, get title() { return chapter.title; } });
  chapter.sections.forEach((id, index) => pages.push({
    kind: "section", key: id, href: `#/c/${id}`, number: `${chapter.number}.${index + 1}`, chapter,
    get title() { return byId.get(id)?.title ?? id; },
  }));
}
pages.forEach((page, index) => { page.index = index; });

const sectionPage = new Map(pages.filter(page => page.kind === "section").map(page => [page.key, page]));
const chapterPage = new Map(pages.filter(page => page.kind === "chapter").map(page => [page.key, page]));
const guidePage = new Map(pages.filter(page => page.kind === "chapter" && page.chapter.guide).map(page => [page.chapter.guide, page]));

export const introPage = pages[0];
/** The page of a concept, of a chapter (by id), or of a guide (by route name). */
export const pageOfConcept = id => sectionPage.get(id) ?? null;
export const pageOfChapter = id => chapterPage.get(id) ?? null;
export const pageOfGuide = route => guidePage.get(route) ?? null;
/** "5.2" for a concept in the book. */
export const sectionNumber = id => sectionPage.get(id)?.number ?? "";

/** A link to a page of the book with its number: "5.2 Theorem 1：奇奇异向量与唯一性". */
export function pageLink(page, cls = "") {
  return `<a${cls ? ` class="${cls}"` : ""} href="${page.href}"><span class="book-num">${page.kind === "chapter" ? page.chapter.label : page.number}</span>${escapeHTML(page.title)}</a>`;
}

/** The heading of a page: "5.2 Theorem 1：…", "第 5 章 公式与 Theorem 1", "导言". */
export function pageHeading(page) {
  if (page.kind === "intro") return escapeHTML(page.title);
  return `<span class="book-num">${page.kind === "chapter" ? page.chapter.label : page.number}</span>${escapeHTML(page.title)}`;
}

/** The breadcrumbs above the title: the part, and for a section its chapter. */
export function crumbsHTML(page) {
  const items = [`<a href="#/book">${tr("正文", "Text")}</a>`];
  if (page.chapter) {
    const part = page.chapter.part;
    items.push(`<span>${escapeHTML([part.label, part.title].filter(Boolean).join(" "))}</span>`);
    if (page.kind === "section") items.push(`<a href="${page.chapter.href}">${escapeHTML(`${page.chapter.label} ${page.chapter.title}`)}</a>`);
  }
  return `<div class="crumbs book-crumbs">${items.join(" › ")}</div>`;
}

/** The previous and the next page, in the order of the book. */
export function pagerHTML(page) {
  const previous = pages[page.index - 1];
  const next = pages[page.index + 1];
  const link = (target, cls, label) => target
    ? `<a class="${cls}" href="${target.href}"><small>${label}</small><span>${pageHeading(target)}</span></a>`
    : "<span></span>";
  return `<nav class="pager book-pager" aria-label="${tr("上一节与下一节", "Previous and next")}">${link(previous, "prev", tr("← 上一节", "← Previous"))}${link(next, "next", tr("下一节 →", "Next →"))}</nav>`;
}

/** The sections of a chapter, with their numbers and summaries (the opening page of a chapter). */
export function chapterSectionsHTML(chapter) {
  if (!chapter.sections.length) return "";
  return `
        <section class="book-sections">
          <h2>${tr("本章各节", "Sections of this chapter")}</h2>
          <ol>${chapter.sections.map(id => {
            const page = sectionPage.get(id), concept = byId.get(id);
            return `<li>${pageLink(page)}${concept?.summary ? `<span class="book-summary">${renderMathText(concept.summary)}</span>` : ""}</li>`;
          }).join("")}</ol>
        </section>`;
}

/**
 * The table of contents in the left column: parts, chapters and sections. The current page is
 * marked and its chapter open; the other chapters can be opened and closed.
 */
export function tocHTML(current) {
  const currentChapter = current?.chapter ?? null;
  const item = page => `<li${page === current ? ' class="current" aria-current="page"' : ""}>${pageLink(page)}</li>`;
  const chapterHTML = chapter => {
    const page = chapterPage.get(chapter.id);
    const isCurrent = page === current;
    const head = `<a href="${chapter.href}"${isCurrent ? ' class="current" aria-current="page"' : ""}><span class="book-num">${chapter.number}</span>${escapeHTML(chapter.title)}</a>`;
    if (!chapter.sections.length) return `<li class="book-chapter leaf">${head}</li>`;
    const open = chapter === currentChapter ? " open" : "";
    return `<li class="book-chapter"><details${open}><summary>${head}</summary><ol>${chapter.sections.map(id => item(sectionPage.get(id))).join("")}</ol></details></li>`;
  };
  return `
      <nav class="book-toc" aria-label="${tr("全书目录", "Table of contents")}">
        <a class="book-toc-intro${current === introPage ? " current" : ""}" href="#/book">${escapeHTML(introPage.title)}</a>
        ${parts.map(part => `
        <div class="book-part">
          <div class="book-part-title">${escapeHTML([part.label, part.title].filter(Boolean).join(" "))}</div>
          <ol>${chapters.filter(chapter => chapter.part === part).map(chapterHTML).join("")}</ol>
        </div>`).join("")}
      </nav>`;
}

/**
 * The frame of a page of the book: the table of contents on the left (a drawer on narrow screens),
 * the text in the middle, `aside` on the right. `withPaper` replaces the right column by the PDF
 * reader and keeps the table of contents in the drawer only.
 */
export function bookFrame(page, main, aside, { withPaper = false } = {}) {
  return `
    <div class="page book-layout${withPaper ? " with-paper" : ""}">
      <aside class="book-left">${tocHTML(page)}</aside>
      <div class="book-main">
        <button type="button" class="book-toc-button" data-book-toc aria-expanded="false">☰ ${tr("目录", "Contents")}</button>
        ${main}
      </div>
      ${aside}
    </div>`;
}
