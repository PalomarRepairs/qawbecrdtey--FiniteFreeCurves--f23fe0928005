#!/usr/bin/env python3
"""Report characters in Lean listings that listings cannot place correctly.

The listings package only processes characters up to U+00FF; preamble.tex extends that with
\\lstuniRange over the code blocks below.  A Lean listing that uses a character outside those
blocks is typeset out of order (`(alpha : ...)` comes out as `alpha( : ...)`) with no warning,
so this script checks the sources against the same list.  Keep RANGES in step with
\\lstuniRanges in preamble.tex.

The sources are located relative to this file, not to the working directory, so the script
gives the same answer wherever it is run from.
"""

import re
import sys
import unicodedata
from pathlib import Path

# The book's source directory (`papers/`), i.e. the parent of `tools/`.
BOOK = Path(__file__).resolve().parent.parent

# Every .tex file latexmk reads, matching SOURCES in the Makefile.
PATTERNS = ["main.tex", "preamble.tex", "frontmatter/*.tex", "chapter-*/*.tex", "chapter-*/*/*.tex"]

# (first, last) inclusive, matching \lstuniRanges in preamble.tex, plus listings' own 0x80-0xFF.
RANGES = [
    (0x0080, 0x00FF),
    (0x0100, 0x04FF),
    (0x1D00, 0x1DBF),
    (0x2000, 0x27FF),
    (0x2900, 0x2BFF),
    (0x2C60, 0x2C7F),
    (0x1D400, 0x1D7FF),
]

# The book's Lean listings: excerpts of the library and compiled examples (preamble.tex).
BLOCK = re.compile(r"\\begin\{(?:leanexcerpt\}\{[^}]*|leanexample)\}(.*?)"
                   r"\\end\{(?:leanexcerpt|leanexample)\}", re.S)


def covered(code_point):
    return any(lo <= code_point <= hi for lo, hi in RANGES)


def sources():
    found = set()
    for pattern in PATTERNS:
        found.update(BOOK.glob(pattern))
    return sorted(found)


def main():
    paths = sources()
    if not paths:
        print(f"check-listings: no .tex sources found under {BOOK}", file=sys.stderr)
        return 2
    bad = {}
    for path in paths:
        text = path.read_text(encoding="utf-8")
        for block in BLOCK.finditer(text):
            # Line number in the file of the first line of the block's body.
            first_line = text.count("\n", 0, block.start(1)) + 1
            for offset, line in enumerate(block.group(1).split("\n")):
                for char in line:
                    if ord(char) > 0x7F and not covered(ord(char)):
                        where = f"{path.relative_to(BOOK)}:{first_line + offset}"
                        bad.setdefault(char, set()).add(where)
    if not bad:
        print(f"check-listings: {len(paths)} files, every listing character is covered.")
        return 0
    print("check-listings: characters not covered by \\lstuniRanges in preamble.tex:")
    for char, places in sorted(bad.items(), key=lambda item: ord(item[0])):
        name = unicodedata.name(char, "unnamed")
        where = ", ".join(sorted(places)[:3])
        print(f"  U+{ord(char):04X} {char}  {name}  (at {where})")
    print("Add the containing code block to \\lstuniRanges and to RANGES in this script.")
    return 1


if __name__ == "__main__":
    sys.exit(main())
