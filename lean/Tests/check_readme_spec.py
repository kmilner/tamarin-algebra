#!/usr/bin/env python3
"""The definitions quoted in the top-level README are the source, verbatim.

Each ```lean block of the section "The specification" of ../README.md must
occur, character for character, in the file the paragraph before it links
(the last `lean/TamarinAlgebra/Spec/….lean` link before the block).
"""

from pathlib import Path
import re
import sys

LEAN = Path(__file__).resolve().parents[1]
README = (LEAN.parent / "README.md").read_text()
section = README[README.index("\n## The specification\n"):]
section = section[:section.index("\n## ", 1)]
failures = []
blocks = 0
position = 0
for match in re.finditer(r"```lean\n(.*?)```", section, re.S):
    links = re.findall(r"\]\(lean/(TamarinAlgebra/Spec/[\w/]+\.lean)\)", section[position:match.start()])
    position = match.end()
    if not links:
        failures.append(f"block {blocks + 1} names no source file")
        continue
    source = (LEAN / links[-1]).read_text()
    if match.group(1) not in source:
        failures.append(f"block {blocks + 1} is not verbatim in {links[-1]}")
    blocks += 1
if failures or blocks == 0:
    print("\n".join(failures) or "no quoted definitions found")
    sys.exit(1)
print(f"README quotes {blocks} definitions verbatim")
