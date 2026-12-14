"""
Write the tick table of every documented function into the Results section
of its document (ARCHITECTURE.md section 10).

Usage: python3 -I tests/runner/tick_tables.py RESULTS_DIR BUILD_DIR [EVIDENCE_DIR]

OS ticks require a completed target suite and a function-specific PASS.
A call graph does not establish coverage. Proof ticks require the pinned
CI replay results for the current build and every supported OS of the ISA.
Without a successful proof job, all proof cells are cleared.
"""

import glob
import os
import re
import sys
from pathlib import Path

OSES = ("linux", "windows", "macos")
ISAS = (("x86_64", "x86-64"), ("arm64", "ARM64"), ("riscv64", "RISC-V"))
SUPPORTED = {(o, i) for o in OSES for i, _ in ISAS} - {("windows", "riscv64"), ("macos", "riscv64")}
TICK = "✅"
MARKER = "<!-- CI generates the tick table for each function here. -->"


OS_NAMES = {"Linux": "linux", "Windows": "windows", "macOS": "macos"}
os_of = {}


def documented():
    """[(path, [(function, role)])] in document order; os_of gets the "- OS:" lines."""
    os_of.clear()
    docs = []
    for path in sorted(glob.glob("docs/reference/*.md")):
        functions, current = [], None
        with open(path, encoding="utf-8") as f:
            for line in f:
                m = re.match(r"## Function `([^`]+)`", line)
                if m:
                    current = [m.group(1), None]
                    functions.append(current)
                elif line.startswith("## "):
                    current = None
                elif current:
                    m = re.match(r"- Role: (L[012])\.", line)
                    if m:
                        current[1] = m.group(1)
                    m = re.match(r"- OS: ([\w, ]+)\.", line)
                    if m:
                        os_of[current[0]] = {OS_NAMES.get(n.strip()) for n in m.group(1).split(",")}
        if functions:
            docs.append((path, [tuple(f) for f in functions]))
    return docs


def passed(results_dir, os_name, isa):
    path = os.path.join(results_dir, f"results-{os_name}-{isa}.txt")
    if not os.path.exists(path):
        return set()
    with open(path, encoding="utf-8", errors="replace") as f:
        return {m.group(1) for m in re.finditer(r"^FUNCTION (\S+) PASS\s*$", f.read(), re.M)}


def table(function, results, verified):
    lines = [f"### `{function}`", "", "| ISA | Linux | Windows | macOS | `equal` |", "|---|---|---|---|---|"]
    for isa, label in ISAS:
        cells = [TICK if (o, isa) in SUPPORTED and o in os_of.get(function, {o})
                 and function in results.get((o, isa), set()) else "" for o in OSES]
        proof = TICK if (function, isa) in verified else ""
        lines.append("| " + " | ".join([label] + cells + [proof]) + " |")
    return "\n".join(lines)


def main(results_dir, build_dir, evidence=None):
    docs = documented()
    verified = set()
    if evidence:
        sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verification"))
        from ci_evidence import checked
        verified = checked(evidence, build_dir, os.environ["SOURCE_SHA"], os.environ["REVIEW_SHA"],
                           os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"])
    results = {target: passed(results_dir, *target) for target in SUPPORTED}
    for path, functions in docs:
        with open(path, encoding="utf-8") as f:
            text = f.read()
        m = re.search(r"^## Results\n", text, re.M)
        if not m:
            sys.exit(f"{path}: no Results section")
        end = re.search(r"^## ", text[m.end():], re.M)
        rest = text[m.end() + end.start():] if end else ""
        tables = "\n\n".join(table(f, results, verified) for f, _ in functions)
        new = text[: m.end()] + "\n" + MARKER + "\n\n" + tables + "\n" + ("\n" + rest if rest else "")
        if new != text:
            with open(path, "w", encoding="utf-8") as f:
                f.write(new)
            print(f"updated {path}")


if __name__ == "__main__":
    if len(sys.argv) not in (3, 4):
        sys.exit("usage: tick_tables.py RESULTS_DIR BUILD_DIR [EVIDENCE_DIR]")
    main(*sys.argv[1:])
