#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. All rights reserved.
"""Check the additional module inventory, source restrictions and axiom dependencies."""
from pathlib import Path
import argparse
import re
import subprocess

import audit


ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT / "GranularArching"
PUBLIC = re.compile(
    r"^(?:@\[[^\n]*?\]\s+)?(theorem|lemma|def|structure|abbrev) ([^\s{(:]+)", re.MULTILINE
)
IMPORT = re.compile(r"^public import GranularArching\.Theorems\.(\w+)$", re.MULTILINE)


def entries(label, text):
    """Read public declarations in these modules, including nested namespaces."""
    stack, rows = [], []
    for line in text.splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif stack and line.split()[:2] == ["end", stack[-1]] and line.startswith("end "):
            stack.pop()
        elif match := PUBLIC.match(line):
            if not stack:
                raise ValueError(f"Missing namespace in {label} for {line}")
            rows.append((label, match[1], ".".join([*stack, match[2]])))
    if stack:
        raise ValueError(f"Unclosed namespace in {label}")
    return rows


def inventory():
    modules = IMPORT.findall((LIBRARY / "Extended.lean").read_text(encoding="utf-8"))
    if not modules or sorted(set(modules)) != modules:
        raise ValueError("Expected a sorted, distinct, nonempty module list")
    rows = []
    for label in modules:
        path = LIBRARY / "Theorems" / f"{label}.lean"
        rows.extend(entries(label, path.read_text(encoding="utf-8")))
    names = [row[2] for row in rows]
    if len(set(names)) != len(names):
        raise ValueError("Duplicate entries")
    return rows


def table(rows):
    records = [("module", "kind", "declaration"), *rows]
    return "".join("\t".join(row) + "\n" for row in records)


def verify(rows):
    expected = (ROOT / "EXTENDED_CLAIMS.tsv").read_text(encoding="utf-8")
    if table(rows) != expected:
        raise ValueError("The declaration inventory differs from the additional source files")
    audit.scan_sources()
    subprocess.run(["lake", "--no-cache", "build", "GranularArching.Extended"],
                   cwd=ROOT, check=True)
    names = [row[2] for row in rows]
    query = "import GranularArching.Extended\n" + "".join(
        f"#print axioms {name}\n" for name in names
    )
    run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                         input=query, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, encoding="utf-8")
    print(run.stdout, end="")
    run.check_returncode()
    audit.parse_reports(names, run.stdout)
    proofs = sum(kind in ("theorem", "lemma") for _, kind, _ in rows)
    print(f"PASS {proofs} named proofs in {len(rows)} public declarations, "
          f"{len({row[0] for row in rows})} additional modules")


def self_test():
    sample = "namespace A.B\nprivate lemma helper : True := trivial\nnamespace C\n@[simp] theorem main : True := helper\nend C\nend A.B"
    expected = [("Example", "theorem", "A.B.C.main")]
    if entries("Example", sample) != expected:
        raise ValueError("Incorrect source discovery")
    if table(expected) != "module\tkind\tdeclaration\nExample\ttheorem\tA.B.C.main\n":
        raise ValueError("Incorrect inventory layout")
    audit.self_test()
    print("PASS Extension inventory controls.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--inventory", action="store_true")
    group.add_argument("--test", action="store_true")
    args = parser.parse_args()
    if args.test:
        self_test()
    elif args.inventory:
        print(table(inventory()), end="")
    else:
        verify(inventory())


if __name__ == "__main__":
    main()
