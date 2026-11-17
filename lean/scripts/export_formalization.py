#!/usr/bin/env python3
"""Export the formalization registry for the website at the root of this repository.

Reads `docs/formalization.yaml`, looks up every listed Lean declaration in the sources (file,
line, docstring, statement), validates the cross references, and writes
`docs/formalization.json`.

Usage:  python3 scripts/export_formalization.py [--check]

With `--check` nothing is written; the exit status is non-zero if the registry does not match
the sources or if `docs/formalization.json` is out of date.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
REGISTRY = ROOT / "docs" / "formalization.yaml"
OUTPUT = ROOT / "docs" / "formalization.json"

DECL = r"(theorem|lemma|def|structure|inductive|abbrev|instance)"
PREFIX = r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
STATUSES = {"proved", "stated", "planned", "not-planned"}
KINDS = {"theorem", "lemma", "definition", "construction", "conjecture"}
PAPER_STATUSES = {"certified", "proved", "stated", "definition", "not-formalized", "informal"}


def find_declaration(lines, name):
    """Return (index, keyword) of the declaration of `name` in `lines`."""
    parts = name.split(".")
    for start in range(len(parts)):
        candidate = re.escape(".".join(parts[start:]))
        pattern = re.compile(PREFIX + DECL + r"\s+" + candidate + r"(?![\w.'])")
        for index, line in enumerate(lines):
            match = pattern.match(line)
            if match:
                return index, match.group(1)
    return None, None


def docstring_before(lines, index):
    """The `/-- ... -/` block right above the declaration (skipping attribute lines)."""
    cursor = index - 1
    while cursor >= 0 and re.match(r"^(@\[|open .* in$|include .* in$|variable .* in$)", lines[cursor]):
        cursor -= 1
    if cursor < 0 or not lines[cursor].rstrip().endswith("-/"):
        return ""
    end = cursor
    while cursor >= 0 and "/--" not in lines[cursor]:
        cursor -= 1
    if cursor < 0:
        return ""
    text = "\n".join(lines[cursor:end + 1]).strip()
    text = re.sub(r"^/--\s*", "", text)
    text = re.sub(r"\s*-/$", "", text)
    return text


def statement_from(lines, index, keyword):
    """The statement: up to `:=`, or the whole block for structures, inductives and
    definitions by pattern matching."""
    block = []
    whole_block = keyword in ("structure", "inductive")
    for line in lines[index:]:
        if not line.strip():
            break
        if not whole_block:
            if line.strip().startswith("|"):
                whole_block = True
            elif ":=" in line:
                head = line.split(":=")[0].rstrip()
                if head:
                    block.append(head)
                break
        block.append(line.rstrip())
    return "\n".join(block)


def git(*args):
    return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True).stdout.strip()


def build():
    registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
    errors = []
    groups = {group["id"] for group in registry["groups"]}
    ids = [item["id"] for item in registry["items"]]
    for duplicate in {i for i in ids if ids.count(i) > 1}:
        errors.append(f"duplicate item id: {duplicate}")
    sources = {}
    certified = []
    for item in registry["items"]:
        where = f"item {item['id']}"
        if not isinstance(item.get("certified", []), list):
            errors.append(f"{where}: `certified` must be a list of target names")
            item["certified"] = []
        if item.get("group") not in groups:
            errors.append(f"{where}: unknown group {item.get('group')!r}")
        if item.get("status") not in STATUSES:
            errors.append(f"{where}: unknown status {item.get('status')!r}")
        if item.get("kind") not in KINDS:
            errors.append(f"{where}: unknown kind {item.get('kind')!r}")
        for used in item.get("uses", []):
            if used not in ids:
                errors.append(f"{where}: uses unknown item {used!r}")
        for link in re.findall(r"\(#/item/([a-z0-9-]+)\)", item.get("notes", "") + item.get("summary", "")):
            if link not in ids:
                errors.append(f"{where}: links to unknown item {link!r}")
        if item["status"] in ("proved", "stated") and not item.get("lean"):
            errors.append(f"{where}: {item['status']} but no Lean declaration listed")
        # `stated`: the statement is written in Lean and is not proved. Such an item must not carry
        # certified targets, so that nothing about it can be read as "checked by comparator".
        if item["status"] == "stated" and item.get("certified"):
            errors.append(f"{where}: stated (not proved) but lists certified targets")
        if item.get("kind") == "conjecture" and item["status"] == "proved":
            errors.append(f"{where}: a conjecture cannot be marked proved; use kind theorem")
        for entry in item.get("lean", []):
            path = ROOT / entry["file"]
            if not path.exists():
                errors.append(f"{where}: missing file {entry['file']}")
                continue
            if entry["file"] not in sources:
                sources[entry["file"]] = path.read_text(encoding="utf-8").split("\n")
            lines = sources[entry["file"]]
            index, keyword = find_declaration(lines, entry["name"])
            if index is None:
                errors.append(f"{where}: {entry['name']} not found in {entry['file']}")
                continue
            entry["line"] = index + 1
            entry["keyword"] = keyword
            entry["doc"] = docstring_before(lines, index)
            entry["code"] = statement_from(lines, index, keyword)
        for target in item.get("certified", []):
            if not any(e["name"] == target for e in item.get("lean", [])):
                errors.append(f"{where}: certified target {target} is not among its Lean declarations")
            certified.append(target)
    used_by = {i: [] for i in ids}
    for item in registry["items"]:
        for used in item.get("uses", []):
            if used in used_by:
                used_by[used].append(item["id"])
    for item in registry["items"]:
        item["usedBy"] = used_by[item["id"]]
    # Every certified target must be listed in a comparator configuration, and conversely.
    configured = []
    for config in sorted((ROOT / "comparator").glob("*.json")):
        configured += json.loads(config.read_text(encoding="utf-8"))["theorem_names"]
    for target in sorted(set(certified) - set(configured)):
        errors.append(f"certified target {target} is in no comparator/*.json")
    for target in sorted(set(configured) - set(certified)):
        errors.append(f"comparator target {target} is not listed as certified in the registry")
    # The inventory of the paper's numbered items.
    sections = {section["id"] for section in registry.get("paperSections", [])}
    by_id = {item["id"]: item for item in registry["items"]}
    for entry in registry.get("paperItems", []):
        where = f"paper item {entry.get('label')!r}"
        if entry.get("section") not in sections:
            errors.append(f"{where}: unknown section {entry.get('section')!r}")
        if entry.get("status") not in PAPER_STATUSES:
            errors.append(f"{where}: unknown status {entry.get('status')!r}")
        for used in entry.get("items", []):
            if used not in by_id:
                errors.append(f"{where}: refers to unknown item {used!r}")
        covering = [by_id[i] for i in entry.get("items", []) if i in by_id]
        if entry.get("status") == "certified" and not any(i.get("certified") for i in covering):
            errors.append(f"{where}: marked certified but no covering item has a certified target")
        if entry.get("status") in ("certified", "proved") and \
                not any(i["status"] == "proved" for i in covering):
            errors.append(f"{where}: marked {entry['status']} but no covering item is proved")
        if entry.get("status") == "stated" and \
                not any(i["status"] == "stated" for i in covering):
            errors.append(f"{where}: marked stated but no covering item is stated")
        if entry.get("status") == "stated" and all(i["status"] == "proved" for i in covering):
            errors.append(f"{where}: marked stated but every covering item is proved")
        if entry.get("status") == "definition" and \
                not any(i["status"] in ("proved", "stated") for i in covering):
            errors.append(f"{where}: marked definition but no covering item is proved or stated")
        if entry.get("status") == "not-formalized" and any(i["status"] == "proved" for i in covering):
            errors.append(f"{where}: marked not-formalized but a covering item is proved")
    # The layout's trust invariant: the statement files (Challenge/) and the trusted definitions
    # (OddSingularVector/Defs/) import nothing of this repository outside OddSingularVector/Defs/.
    for path in sorted((ROOT / "Challenge").glob("*.lean")) + \
            sorted((ROOT / "OddSingularVector" / "Defs").glob("*.lean")):
        for line in path.read_text(encoding="utf-8").split("\n"):
            match = re.match(r"^import (\S+)", line)
            if match and not match.group(1).startswith(("Mathlib.", "OddSingularVector.Defs.")):
                errors.append(f"{path.relative_to(ROOT)}: imports {match.group(1)}, which is "
                              "outside OddSingularVector/Defs/")
    # Text that still contains `sorry` in a listed file would contradict "proved".
    for file, lines in sources.items():
        if file.startswith("Challenge"):
            continue
        for number, line in enumerate(lines, 1):
            if re.search(r"\bsorry\b", line) and "`sorry`" not in line:
                errors.append(f"{file}:{number}: contains sorry")
    registry["source"] = {
        "commit": git("rev-parse", "HEAD"),
        "date": git("log", "-1", "--format=%cs"),
        "certifiedTargets": len(set(certified)),
        "leanLines": sum(len(p.read_text(encoding="utf-8").split("\n"))
                         for p in sorted((ROOT / "OddSingularVector").rglob("*.lean"))),
    }
    return registry, errors


def main():
    check = "--check" in sys.argv[1:]
    registry, errors = build()
    for error in errors:
        print(f"error: {error}", file=sys.stderr)
    if errors:
        return 1
    text = json.dumps(registry, ensure_ascii=False, indent=2) + "\n"
    proved = sum(1 for item in registry["items"] if item["status"] == "proved")
    stated = sum(1 for item in registry["items"] if item["status"] == "stated")
    declarations = sum(len(item.get("lean", [])) for item in registry["items"])
    if check:
        def without_source(value):
            data = json.loads(value)
            data.pop("source", None)
            return data
        if not OUTPUT.exists() or without_source(OUTPUT.read_text(encoding="utf-8")) != without_source(text):
            print("error: docs/formalization.json is out of date; run scripts/export_formalization.py",
                  file=sys.stderr)
            return 1
        print(f"formalization registry ok: {len(registry['items'])} items, {proved} proved, {stated} stated (not proved), "
              f"{declarations} declarations")
        return 0
    OUTPUT.write_text(text, encoding="utf-8")
    print(f"wrote {OUTPUT.relative_to(ROOT)}: {len(registry['items'])} items, {proved} proved, {stated} stated (not proved), "
          f"{declarations} declarations")
    return 0


if __name__ == "__main__":
    sys.exit(main())
