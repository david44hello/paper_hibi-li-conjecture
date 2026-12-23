#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
# version 2.10 - Every theorem depends on Lean's standard axioms only, and none has a result of another work among its hypotheses.
"""Audit HibiLi.Paper. Run it through scripts/check.sh.

usage: audit.py             build the library, ask Lean for the axioms of every theorem and compare the result with AUDIT.md
       audit.py --initial   the same, but write the table to .lake/hibili-audit/AUDIT.md
       audit.py --test      check the sources, the comparison file and the parser, without Lean"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".lake/hibili-audit"
STATEMENTS = ROOT / "HibiLi/Paper/Statements.lean"
PREFIX = "HibiLi.Paper."
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
TRANSVERSE = "(hT : s.Transverse)"
TARGETS = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))["theorem_names"]
BANNED = re.compile(r"\b(?:admit|sorryAx|sorry|native_decide|unsafe|extern|implemented_by|csimp|axiom|debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b"
                    r"|\bdecide\s+\+native\b")
REPORT = re.compile(r"^'([\w.']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*$", re.M)
THEOREM = re.compile(r"(?:^/--((?:(?!-/)[\s\S])*)-/\n)?^theorem ([\w']+)\s[\s\S]*?:=(?: by)?$", re.M)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def scan():
    for directory, subdirs, files in os.walk(ROOT):
        subdirs[:] = [name for name in subdirs if name not in {".git", ".lake", "versions"}]
        for name in files:
            if not name.endswith(".lean"):
                continue
            path = Path(directory) / name
            source = path.read_text(encoding="utf-8")
            if path == ROOT / "RegistryChallenge.lean":
                source, count = re.subn(r"^  sorry$", "", source, flags=re.M)
                require(count == len(TARGETS), "Unexpected number of open statements in RegistryChallenge.lean")
            found = BANNED.search(source)
            if found:
                raise ValueError(f"{path.relative_to(ROOT)}:{source.count(chr(10), 0, found.start()) + 1} contains {found.group()!r}")


def theorems(path):
    """Name -> (comment, statement) for every theorem of a file, in order."""
    source = path.read_text(encoding="utf-8")
    entries = {}
    for found in THEOREM.finditer(source):
        name = PREFIX + found[2]
        require(name not in entries, f"Duplicate theorem {name}")
        statement = found[0][found[0].index("theorem "):] if found[1] is None else found[0].split("-/\n", 1)[1]
        entries[name] = (" ".join((found[1] or "").split()), re.sub(r"\s*:=(?: by)?$", "", statement))
    code = re.sub(r"/-(?:(?!-/)[\s\S])*-/", "", source)
    require(all("Cited." not in statement for _, statement in entries.values()), f"A statement in {path} names a result of the namespace HibiLi.Cited")
    require(entries and len(entries) == len(re.findall(r"^theorem ", code, re.M)), f"Malformed statement in {path}")
    return entries


def comparison(library):
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    config["permitted_axioms"] = sorted(config["permitted_axioms"])
    require(config == dict(challenge_module="RegistryChallenge", solution_module="HibiLi", theorem_names=TARGETS, definition_names=[],
                           permitted_axioms=sorted(STANDARD)), "Unexpected comparator configuration")
    challenge = theorems(ROOT / "RegistryChallenge.lean")
    require(list(challenge) == TARGETS and all(challenge[name] == library.get(name) for name in TARGETS), "The statements in RegistryChallenge.lean differ")


def probe(names):
    OUT.mkdir(parents=True, exist_ok=True)
    query = OUT / "Audit.lean"
    query.write_text("import HibiLi.Paper.Statements\n\n" + "".join(f"#print axioms {name}\n" for name in names), encoding="utf-8")
    result = subprocess.run(["lake", "env", "lean", "-j1", str(query.relative_to(ROOT))], cwd=ROOT, capture_output=True, text=True)
    (OUT / "probe.log").write_text(result.stdout + result.stderr, encoding="utf-8")
    require(result.returncode == 0, f"Lean failed with exit {result.returncode}, see {OUT / 'probe.log'}")
    return result.stdout


def parse(output, names):
    reports = {}
    for name, listing in REPORT.findall(output):
        require(name not in reports, f"Two reports for {name}")
        reports[name] = {item.strip() for item in listing.split(",") if item.strip()}
        require(reports[name] <= STANDARD, f"{name} depends on {sorted(reports[name] - STANDARD)}")
    require(set(reports) == set(names), f"Reports and theorems differ: {sorted(set(names) ^ set(reports))[:5]}")
    return reports


def table(library):
    """The comments stand in the table in full, so no condition of a theorem is cut off."""
    transverse = sum(TRANSVERSE in statement for _, statement in library.values())
    lines = ["# The theorems of the library", "",
             f"Written by scripts/audit.py from Lean's reports. The library states {len(library)} theorems in HibiLi/Paper/Statements.lean. Every one is proved from",
             "Lean's three standard axioms alone, and none has a result of another work among its hypotheses.",
             f"{transverse} of them are for a switch whose two subdivisions are transverse (Definition 3.3). By `prop_3_4` every switch is of this kind.",
             "\"Compared\" marks the theorems of RegistryChallenge.lean.", "",
             "| # | Theorem | Place in the paper and content | For a transverse switch | Compared |", "|---:|---|---|---|---|"]
    for index, (name, (comment, statement)) in enumerate(library.items(), 1):
        content = comment.replace("|", "\\|")
        lines.append(f"| {index} | `{name.removeprefix(PREFIX)}` | {content} | {'yes' if TRANSVERSE in statement else ''} | {'yes' if name in TARGETS else ''} |")
    return "\n".join(lines) + "\n"


def test():
    names = [PREFIX + "one", PREFIX + "two'"]
    good = f"'{names[0]}' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n'{names[1]}' does not depend on any axioms\n"
    require(parse(good, names) == {names[0]: STANDARD, names[1]: set()}, "The parser misses a wrapped list")
    for bad in (good.replace("propext", "sorryAx"), good + good, good.replace("two'", "three"), good.splitlines()[0]):
        try:
            parse(bad, names)
        except ValueError:
            continue
        raise ValueError("The parser accepts a wrong report")


def run(options):
    scan()
    library = theorems(STATEMENTS)
    comparison(library)
    if options.test:
        test()
        print(f"Sources, comparison file and parser tests passed for {len(library)} theorems.")
        return
    subprocess.run(["lake", "build", "HibiLi"], cwd=ROOT, check=True)
    parse(probe(library), library)
    report = table(library)
    if options.initial:
        (OUT / "AUDIT.md").write_text(report, encoding="utf-8")
        print("Table written to .lake/hibili-audit/AUDIT.md.")
        return
    require((ROOT / "AUDIT.md").read_text(encoding="utf-8") == report, "AUDIT.md differs from Lean's reports")
    print(f"Verified {len(library)} theorems against AUDIT.md using only standard axioms.")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--test", action="store_true")
    modes.add_argument("--initial", action="store_true")
    try:
        run(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"Audit failed: {error}")


if __name__ == "__main__":
    main()
