export function parseHash(hash) {
  const raw = hash.replace(/^#/, "") || "/";
  const separator = raw.indexOf("?");
  const path = separator < 0 ? raw : raw.slice(0, separator);
  const query = separator < 0 ? "" : raw.slice(separator + 1);
  const parts = path.split("/").filter(Boolean).map(part => {
    try { return decodeURIComponent(part); } catch { return part; }
  });
  return { name: parts[0] ?? "home", arg: parts[1] ?? null, rest: parts.slice(1), params: new URLSearchParams(query) };
}
