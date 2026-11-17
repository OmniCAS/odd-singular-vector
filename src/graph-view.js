import cytoscape from "cytoscape";
import dagre from "cytoscape-dagre";

cytoscape.use(dagre);

function visualLength(text) {
  let total = 0;
  for (const char of text) total += /[\u2e80-\u9fff\uff00-\uffef]/.test(char) ? 1 : 0.56;
  return total;
}

function nodeSize(label) {
  const width = Math.min(176, Math.max(64, visualLength(label) * 12.5 + 22));
  const lines = Math.ceil((visualLength(label) * 12.5) / 150);
  return { width, height: 16 * Math.max(1, lines) + 16 };
}

/** Mixes two #rrggbb colours (share of `b`). */
function mix(a, b, share) {
  const parse = hex => (/^#[0-9a-f]{6}$/i.test(hex) ? [1, 3, 5].map(i => parseInt(hex.slice(i, i + 2), 16)) : null);
  const x = parse(a), y = parse(b);
  if (!x || !y) return a;
  return `#${x.map((v, i) => Math.round(v * (1 - share) + y[i] * share).toString(16).padStart(2, "0")).join("")}`;
}

/**
 * Draws a dependency graph. `concepts`: { id, title, layer, status, deps, formalized? }; arrows
 * go from a prerequisite to what uses it. Returns controls: fit, zoom(factor), center(id),
 * select(id) (as a click on the node), mark(ids) (outline matches, e.g. of a search), destroy.
 */
export function mountGraph(container, options) {
  const { concepts, focusId, highlight, direction, colorOf, onSelect, initialCenter } = options;
  const ids = new Set(concepts.map((concept) => concept.id));
  const elements = [];
  for (const concept of concepts) {
    const { width, height } = nodeSize(concept.title);
    elements.push({
      data: {
        id: concept.id,
        label: concept.title,
        color: colorOf(concept.layer),
        width,
        height,
      },
      classes: [concept.status, concept.id === focusId ? "focus" : "", concept.formalized ? "lean" : ""].filter(Boolean).join(" "),
    });
  }
  for (const concept of concepts) {
    for (const dep of concept.deps) {
      if (ids.has(dep)) {
        elements.push({ data: { id: `${dep}->${concept.id}`, source: dep, target: concept.id } });
      }
    }
  }

  const styles = getComputedStyle(document.documentElement);
  const text = styles.getPropertyValue("--text").trim() || "#1f2937";
  const surface = styles.getPropertyValue("--surface").trim() || "#ffffff";
  const muted = styles.getPropertyValue("--edge").trim() || "#94a3b8";
  const accent = styles.getPropertyValue("--accent").trim() || "#0d6b63";
  const copper = styles.getPropertyValue("--accent-2").trim() || "#a14f1a";
  const leanFill = mix(surface, copper, 0.16);

  const cy = cytoscape({
    container,
    elements,
    minZoom: 0.08,
    maxZoom: 2.5,
    wheelSensitivity: 0.25,
    style: [
      {
        selector: "node",
        style: {
          shape: "round-rectangle",
          width: "data(width)",
          height: "data(height)",
          label: "data(label)",
          "font-size": 12,
          "min-zoomed-font-size": 7,
          "text-wrap": "wrap",
          "text-max-width": 150,
          "text-valign": "center",
          "text-halign": "center",
          color: text,
          "background-color": surface,
          "border-width": 2,
          "border-color": "data(color)",
        },
      },
      // Shapes by state: conjecture (cut corners), computed only or not formalized (dashed),
      // stated only (dotted), proved in Lean and certified (tag).
      { selector: "node.conjecture", style: { shape: "cut-rectangle", "border-width": 3 } },
      { selector: "node.idea", style: { "border-style": "dashed" } },
      { selector: "node.computed", style: { "border-style": "dashed" } },
      { selector: "node.planned", style: { "border-style": "dashed" } },
      { selector: "node.stated", style: { "border-style": "dotted", "border-width": 3 } },
      { selector: "node.lean-certified", style: { shape: "round-tag" } },
      { selector: "node.lean", style: { "background-color": leanFill } },
      {
        selector: "node.focus",
        style: { "background-color": "data(color)", color: "#ffffff", "border-width": 3 },
      },
      {
        selector: "edge",
        style: {
          width: 1.2,
          "curve-style": "bezier",
          "line-color": muted,
          "target-arrow-color": muted,
          "target-arrow-shape": "triangle",
          "arrow-scale": 0.8,
          opacity: 0.75,
        },
      },
      { selector: ".faded", style: { opacity: 0.12 } },
      { selector: ".dim", style: { opacity: 0.22 } },
      { selector: "node.upstream", style: { "border-width": 3 } },
      {
        selector: "edge.lit",
        style: { width: 2.2, "line-color": copper, "target-arrow-color": copper, opacity: 1 },
      },
      {
        selector: "edge.lit-down",
        style: { width: 2, "line-color": accent, "target-arrow-color": accent, opacity: 0.9 },
      },
      { selector: "edge.near", style: { width: 2, "line-color": text, "target-arrow-color": text, opacity: 0.85 } },
      { selector: "node.match", style: { "border-width": 4, "border-color": copper, "underlay-color": copper, "underlay-opacity": 0.2, "underlay-padding": 6 } },
      { selector: "node:selected", style: { "overlay-color": copper, "overlay-opacity": 0.18 } },
    ],
    layout: {
      name: "dagre",
      rankDir: direction,
      nodeSep: 16,
      rankSep: 46,
      edgeSep: 6,
      fit: true,
      padding: 24,
    },
  });

  const clear = () => cy.elements().removeClass("faded lit lit-down upstream");
  const emphasize = (id) => {
    const node = cy.getElementById(id);
    if (node.empty()) return;
    const up = node.predecessors();
    const down = node.successors();
    cy.elements().addClass("faded");
    node.removeClass("faded");
    up.removeClass("faded");
    down.removeClass("faded");
    up.nodes().addClass("upstream");
    up.edges().addClass("lit");
    down.edges().addClass("lit-down");
  };

  // Hover: the node, its direct prerequisites and the concepts using it directly.
  cy.on("mouseover", "node", (event) => {
    const near = event.target.closedNeighborhood();
    cy.elements().not(near).addClass("dim");
    near.edges().addClass("near");
    container.style.cursor = "pointer";
  });
  cy.on("mouseout", "node", () => {
    cy.elements().removeClass("dim near");
    container.style.cursor = "";
  });

  cy.on("tap", "node", (event) => {
    clear();
    emphasize(event.target.id());
    onSelect?.(event.target.id());
  });
  cy.on("tap", (event) => {
    if (event.target === cy) {
      clear();
      onSelect?.(null);
    }
  });

  if (highlight) emphasize(highlight);

  // A large graph fitted into the window is too small to read: open it at a readable zoom,
  // centred on `initialCenter` (the focus, or the main result); "fit" still shows everything.
  const READABLE = 0.55;
  if (cy.zoom() < READABLE * 0.75) {
    const center = cy.getElementById(initialCenter ?? focusId ?? "");
    cy.zoom(READABLE);
    if (!center.empty()) cy.center(center); else cy.center();
  }

  const select = (id) => {
    const node = cy.getElementById(id);
    if (node.empty()) return;
    clear();
    cy.nodes().unselect();
    node.select();
    emphasize(id);
    cy.animate({ center: { eles: node }, zoom: Math.max(cy.zoom(), 0.8) }, { duration: 300 });
    onSelect?.(id);
  };

  return {
    fit: () => cy.animate({ fit: { eles: cy.elements(), padding: 24 } }, { duration: 250 }),
    zoom: (factor) => cy.animate({
      zoom: { level: Math.min(cy.maxZoom(), Math.max(cy.minZoom(), cy.zoom() * factor)), renderedPosition: { x: cy.width() / 2, y: cy.height() / 2 } },
    }, { duration: 150 }),
    select,
    mark: (ids) => {
      cy.nodes().removeClass("match");
      const nodes = cy.collection(ids.map(id => cy.getElementById(id)).filter(node => !node.empty()));
      nodes.addClass("match");
      if (nodes.length && nodes.length <= 12) cy.animate({ fit: { eles: nodes, padding: 80 } }, { duration: 250 });
      return nodes.length;
    },
    center: (id) => {
      const node = cy.getElementById(id);
      if (!node.empty()) cy.animate({ center: { eles: node }, zoom: Math.max(cy.zoom(), 0.9) });
    },
    destroy: () => cy.destroy(),
  };
}
