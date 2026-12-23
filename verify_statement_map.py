"""Check that the human-maintained Lean statement map still matches the files.

This checks declaration names and metadata only.  It is not a proof checker and
does not check the mathematical matching of theorem statements.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MAP_FILE = ROOT / "statement_map.json"
ALLOWED_STATUS = {"formalized", "partial", "open"}


def _declaration_pattern(name: str) -> re.Pattern:
    return re.compile(
        rf"(?m)^\s*(?:theorem|lemma|def|noncomputable\s+def|abbrev|structure)\s+"
        rf"{re.escape(name)}\b"
    )


def verify() -> dict:
    data = json.loads(MAP_FILE.read_text(encoding="utf-8"))
    errors: list[str] = []
    source_labels_checked = 0
    entries = data.get("entries")
    if not isinstance(entries, list) or not entries:
        return {"ok": False, "entries": 0, "errors": ["missing entries"]}
    seen: set[str] = set()
    for entry in entries:
        eid = entry.get("id")
        if not eid:
            errors.append("entry without id")
            continue
        if eid in seen:
            errors.append(f"duplicate id: {eid}")
        seen.add(eid)
        status = entry.get("status")
        if status not in ALLOWED_STATUS:
            errors.append(f"{eid}: bad status {status!r}")
        if not entry.get("source"):
            errors.append(f"{eid}: missing source")
        source_file = entry.get("source_file")
        source_label = entry.get("source_label")
        if source_file or source_label:
            if not source_file or not source_label:
                errors.append(f"{eid}: source_file and source_label must be paired")
            else:
                source_path = ROOT / source_file
                if not source_path.exists():
                    errors.append(f"{eid}: source file not found: {source_file}")
                else:
                    source_text = source_path.read_text(encoding="utf-8")
                    if f"\\label{{{source_label}}}" not in source_text:
                        errors.append(
                            f"{eid}: source label not found: {source_label} in {source_file}"
                        )
                    else:
                        source_labels_checked += 1
        lean_file = entry.get("lean_file")
        declarations = entry.get("declarations", [])
        if status in {"formalized", "partial"}:
            if not lean_file:
                errors.append(f"{eid}: missing lean_file for {status}")
                continue
            path = ROOT / lean_file
            if not path.exists():
                errors.append(f"{eid}: file not found: {lean_file}")
                continue
            text = path.read_text(encoding="utf-8")
            if not declarations:
                errors.append(f"{eid}: no declarations listed")
            for name in declarations:
                if not _declaration_pattern(name).search(text):
                    errors.append(f"{eid}: declaration not found: {name} in {lean_file}")
        elif status == "open":
            if lean_file is not None or declarations:
                errors.append(f"{eid}: open entry should not claim a Lean file/declaration")
    return {
        "ok": not errors,
        "entries": len(entries),
        "formalized": sum(1 for e in entries if e.get("status") == "formalized"),
        "partial": sum(1 for e in entries if e.get("status") == "partial"),
        "open": sum(1 for e in entries if e.get("status") == "open"),
        "source_labels_checked": source_labels_checked,
        "errors": errors,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)
    result = verify()
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        print(f"statement map: {result['entries']} entries")
        print(f"  formalized={result['formalized']} partial={result['partial']} open={result['open']}")
        if result["ok"]:
            print("  OK")
        else:
            for error in result["errors"]:
                print(f"  ERROR {error}")
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
