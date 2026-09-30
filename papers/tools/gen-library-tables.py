#!/usr/bin/env python3
"""Regenerate Appendix C's module tables (papers/chapter-C/section-1/subsection-*.tex).

One longtable per library, one row per module, described by the title line (`# ...`) of the
module's docstring.  Run after adding, removing or renaming a module, or changing a title:
    python3 papers/tools/gen-library-tables.py
With --check (run by `make`) nothing is written: the exit status is 1 if a table is stale.
"""
import re, glob, os, sys
from pathlib import Path
ROOT = str(Path(__file__).resolve().parent.parent.parent)
OUT = ROOT + "/papers/chapter-C/section-1"

def escape_text(s):
    return (s.replace("\\", r"\textbackslash{}").replace("&", r"\&").replace("%", r"\%")
            .replace("#", r"\#").replace("_", r"\_").replace("$", r"\$")
            .replace("{", r"\{").replace("}", r"\}")
            .replace("^", r"\^{}").replace("~", r"\~{}"))

def tex_escape(s):
    out = []
    for part in re.split(r"(`[^`]*`)", s):
        if part.startswith("`") and part.endswith("`") and len(part) > 1:
            # `⸨⸩⧸` have no glyph in any font of the book (.claude/rules/book-guards.md).
            code = part[1:-1].replace("⸨", "(").replace("⸩", ")").replace("⧸", "/")
            if any(c in code for c in "%#\\"):
                # \lean is a macro around \path: an argument read by a macro cannot carry `%`, `#`
                # or `\` verbatim (balanced braces are fine). Typeset such code escaped.
                out.append(r"\texttt{" + escape_text(code) + "}")
            else:
                out.append(r"\lean{" + code + "}")
        else:
            out.append(escape_text(part))
    return "".join(out)

def title(path):
    t = open(path, encoding="utf-8").read()
    m = re.search(r"/-!\s*(.*?)-/", t, re.S)
    if not m:
        return ""
    first = m.group(1).strip().split("\n")[0].strip()
    return first.lstrip("#").strip()

GROUPS = [
    ("FiniteFreeCurves", "The main library: the paper", "FiniteFreeCurves"),
    ("Walsh", "The Walsh library", "Walsh"),
    ("Fujie", "The Fujie library", "Fujie"),
    ("HeltonVinnikov", "The Helton--Vinnikov library", "HeltonVinnikov"),
    ("ToMathlib", "\\texttt{ToMathlib}: contributions to Mathlib", "ToMathlib"),
]
tables = {}
for k, (d, heading, slug) in enumerate(GROUPS, start=1):
    files = sorted(glob.glob(f"{ROOT}/{d}/**/*.lean", recursive=True))
    rows = []
    for f in files:
        rel = os.path.relpath(f, ROOT)
        rows.append(r"\file{%s} & %s \\" % (rel, tex_escape(title(f))))
    body = [r"\subsection{%s}\label{ssec:library-%s}" % (heading, slug.lower()), "",
            "%% Generated from the module docstrings; regenerate rather than edit by hand.",
            r"%d modules." % len(files), "",
            r"\begingroup\small",
            r"\begin{longtable}{@{}>{\raggedright\arraybackslash}p{6.2cm}>{\raggedright\arraybackslash}p{9.0cm}@{}}",
            r"\toprule Module & What it contains \\ \midrule \endhead",
            *rows,
            r"\bottomrule", r"\end{longtable}", r"\endgroup", ""]
    tables[f"{OUT}/subsection-{k}.tex"] = ("\n".join(body), f"{d} {len(files)}")
if "--check" in sys.argv[1:]:
    stale = [path for path, (text, _) in tables.items()
             if not os.path.isfile(path) or open(path, encoding="utf-8").read() != text]
    for path in stale:
        print(f"gen-library-tables: {os.path.relpath(path, ROOT)} is stale; "
              "run python3 papers/tools/gen-library-tables.py")
    if not stale:
        print("gen-library-tables: Appendix C agrees with the module docstrings.")
    sys.exit(1 if stale else 0)
os.makedirs(OUT, exist_ok=True)
for path, (text, summary) in tables.items():
    open(path, "w", encoding="utf-8").write(text)
    print(summary)
