#!/usr/bin/env python3
"""Report prose that narrates how the formalization was made rather than what it is.

The book describes the mathematics and its formalization as they stand.  It does not tell the
story of the project (who decided what, what was planned first, which attempt failed); that story
is in `records/`.  This lint flags the vocabulary of that story in the book's prose (TeX comments
and Lean listings are ignored).  A line that genuinely needs a flagged word carries the comment
`% voice-ok` at its end.
"""

import re
import sys
from pathlib import Path

BOOK = Path(__file__).resolve().parent.parent
PATTERNS = ["main.tex", "frontmatter/*.tex", "chapter-*/*.tex", "chapter-*/*/*.tex"]

FORBIDDEN = [
    (r"\bsessions?\b", "a work session"),
    (r"records/", "the project log"),
    (r"\bthe user\b", "the project's owner"),
    (r"\bmilestones?\b", "the planning vocabulary"),
    (r"\b(was|were) planned\b|\bplanned (route|statement|version|milestone)", "a plan"),
    (r"\bwe decided\b|\bit was decided\b|\bdecision\b", "a decision"),
    (r"\bClaude\b|\bagent\b", "the tools that wrote it"),
    (r"\bAI\b", "the tools that wrote it"),  # case-sensitive (see main): not "ai", "Ai"
    (r"\bold book\b|\bfirst draft\b|\bearlier version\b|\bprevious version\b|\bprevious edition\b",
     "an earlier text"),
    (r"\bwas dropped\b|\bwere dropped\b|\bpostponed\b|\bdeferred\b", "the project's history"),
    (r"\bTODO\b|\bFIXME\b|\bXXX\b", "an unfinished passage"),
]

BLOCKS = re.compile(r"\\begin\{(leanexcerpt|leanexample)\}.*?\\end\{\1\}", re.S)


def main():
    problems = []
    files = sorted({p for pattern in PATTERNS for p in BOOK.glob(pattern)})
    for path in files:
        text = path.read_text(encoding="utf-8")
        text = BLOCKS.sub(lambda m: re.sub(r"[^\n]", " ", m.group(0)), text)
        for number, line in enumerate(text.split("\n"), start=1):
            if "% voice-ok" in line:
                continue
            prose = re.sub(r"(?<!\\)%.*", "", line)
            for pattern, what in FORBIDDEN:
                m = re.search(pattern, prose, re.I if pattern != r"\bAI\b" else 0)
                if m:
                    problems.append(f"{path.relative_to(BOOK)}:{number}: "
                                    f"'{m.group(0)}' ({what}): {prose.strip()[:90]}")
    if problems:
        print("check-voice: prose about the making of the formalization:")
        for problem in problems:
            print("  " + problem)
        print("Describe what the formalization is, not how it came about; "
              "mark a genuine use with `% voice-ok`.")
        return 1
    print(f"check-voice: {len(files)} files, no project-history vocabulary.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
