#!/usr/bin/env python3
"""The definitions and statements quoted in the top-level README are the source, verbatim.

Each ```lean block of the section "The specification" of ../README.md must
occur, character for character, in the file the paragraph before it links
(the last `lean/TamarinAlgebra/Spec/….lean` link before the block). Each
```lean block of the section "Using it from Lean" must occur the same way in
the last `lean/TamarinAlgebra/….lean` or `lean/Tests/….lean` file linked
before it: the example in the test that runs it, the theorems in the contract.
"""

from pathlib import Path
import re
import sys

LEAN = Path(__file__).resolve().parents[1]
README = (LEAN.parent / "README.md").read_text()
failures = []
blocks = 0


def check(title: str, link: str) -> int:
    """Check the blocks of one section against the files its links name."""
    global blocks
    start = README.index(f"\n## {title}\n")
    section = README[start:]
    section = section[:section.index("\n## ", 1)]
    found = 0
    position = 0
    for match in re.finditer(r"```lean\n(.*?)```", section, re.S):
        links = re.findall(rf"\]\(lean/({link})\)", section[position:match.start()])
        position = match.end()
        found += 1
        if not links:
            failures.append(f"{title}: block {found} names no source file")
            continue
        source = (LEAN / links[-1]).read_text()
        if match.group(1) not in source:
            failures.append(f"{title}: block {found} is not verbatim in {links[-1]}")
    if found == 0:
        failures.append(f"{title}: no quoted definitions found")
    blocks += found
    return found


check("The specification", r"TamarinAlgebra/Spec/[\w/]+\.lean")
check("Using it from Lean", r"(?:TamarinAlgebra|Tests)/[\w/]+\.lean")
if failures:
    print("\n".join(failures))
    sys.exit(1)
print(f"README quotes {blocks} definitions and statements verbatim")
