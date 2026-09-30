#!/usr/bin/env python3
"""Check the book against the Lean library.

Static checks (always, under a second):
  * every `leanexcerpt` block is a verbatim excerpt of the file it names: its text, with runs of
    whitespace collapsed, occurs in that file.  A line consisting of `-- ⋯` alone is an elision:
    the pieces between elisions must occur in the file in that order;
  * every \\file{...} names a path of the repository;
  * no bare `lstlisting` (every piece of Lean is an excerpt or a compiled example);
  * no `\\decl{...}`, `\\lean{...}` or `\\file{...}` inside math mode (it breaks the display).

With --lean (after `lake build`; tens of seconds):
  * every \\decl{Name} resolves, with `FiniteFree`, `Walsh`, `Fujie` and `HeltonVinnikov` open;
  * every `leanexample` block compiles without `sorry`, each in its own namespace, after
    `import Mathlib`, the five libraries, and `open FiniteFree`.

TeX comments are stripped from the prose only: inside a listing `%` is Lean (`%ₘ`, `a % b`).

The sources are located relative to this file, so the result does not depend on the working
directory.  Exit status 0 when everything passes, 1 otherwise.
"""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

BOOK = Path(__file__).resolve().parent.parent
ROOT = BOOK.parent
PATTERNS = ["main.tex", "preamble.tex", "frontmatter/*.tex", "chapter-*/*.tex", "chapter-*/*/*.tex"]
LIBRARIES = ["FiniteFreeCurves", "ToMathlib", "Walsh", "Fujie", "HeltonVinnikov"]
OPENS = "FiniteFree Walsh Fujie HeltonVinnikov"
ELISION = "-- ⋯"

EXCERPT = re.compile(r"\\begin\{leanexcerpt\}\{([^}]*)\}(.*?)\\end\{leanexcerpt\}", re.S)
EXAMPLE = re.compile(r"\\begin\{leanexample\}(.*?)\\end\{leanexample\}", re.S)
LSTLISTING = re.compile(r"\\begin\{lstlisting\}")
DECL = re.compile(r"\\decl\{([^}]*)\}")
FILE = re.compile(r"\\file\{([^}]*)\}")


def sources():
    found = set()
    for pattern in PATTERNS:
        found.update(BOOK.glob(pattern))
    return sorted(found)


def collapse(text):
    return " ".join(text.split())


def line_of(text, offset):
    return text.count("\n", 0, offset) + 1


def strip_comments(text):
    """Blank out TeX comments, keeping offsets (so line numbers stay right)."""
    return re.sub(r"(?<!\\)%[^\n]*", lambda m: " " * len(m.group(0)), text)


def blank_blocks(text):
    """Blank out the listing environments, keeping offsets."""
    def blank(m):
        return re.sub(r"[^\n]", " ", m.group(0))
    text = EXCERPT.sub(blank, text)
    return EXAMPLE.sub(blank, text)


def math_spans(text):
    """Spans of inline and display math in `text` (comments and listings already blanked)."""
    spans = []
    for m in re.finditer(r"\\\[(.*?)\\\]|(?<!\\)\\\((.*?)\\\)", text, re.S):
        spans.append((m.start(), m.end()))
    envs = r"(equation|align|alignat|flalign|gather|multline|eqnarray|displaymath|math)\*?"
    for m in re.finditer(r"\\begin\{" + envs + r"\}(.*?)\\end\{\1\*?\}", text, re.S):
        spans.append((m.start(), m.end()))
    # inline $...$ (not $$), ignoring escaped \$
    for m in re.finditer(r"(?<![\\$])\$(?!\$)(.+?)(?<![\\])\$", text, re.S):
        spans.append((m.start(), m.end()))
    return spans


class Report:
    def __init__(self):
        self.problems = []

    def add(self, where, message):
        self.problems.append(f"{where}: {message}")


def check_static(report):
    decls = {}
    examples = []
    cache = {}
    for path in sources():
        rel = path.relative_to(BOOK)
        raw = path.read_text(encoding="utf-8")
        text = strip_comments(raw)
        for m in LSTLISTING.finditer(text):
            report.add(f"{rel}:{line_of(text, m.start())}",
                       "bare lstlisting; use leanexcerpt (checked against the library) or "
                       "leanexample (compiled)")
        # Blocks are located in the comment-stripped text (a commented-out block is no block), but
        # their bodies are read from the raw text at the same offsets: `%` in Lean is no comment.
        for m in EXCERPT.finditer(text):
            where = f"{rel}:{line_of(text, m.start())}"
            target = ROOT / m.group(1)
            if not target.is_file():
                report.add(where, f"leanexcerpt names {m.group(1)}, which is not a file")
                continue
            if target not in cache:
                cache[target] = collapse(target.read_text(encoding="utf-8"))
            haystack = cache[target]
            pieces = [[]]
            for line in raw[m.start(2):m.end(2)].split("\n"):
                if line.strip() == ELISION:
                    pieces.append([])
                else:
                    pieces[-1].append(line)
            position = 0
            for piece in pieces:
                needle = collapse("\n".join(piece))
                if not needle:
                    continue
                found = haystack.find(needle, position)
                if found < 0:
                    anywhere = haystack.find(needle)
                    if anywhere >= 0:
                        report.add(where, f"excerpt piece occurs in {m.group(1)} but out of "
                                          f"order: {needle[:80]!r}")
                    else:
                        report.add(where, f"excerpt piece not found in {m.group(1)}: "
                                          f"{needle[:100]!r}")
                    break
                position = found + len(needle)
        for m in EXAMPLE.finditer(text):
            examples.append((f"{rel}:{line_of(text, m.start())}", raw[m.start(1):m.end(1)]))
        prose = blank_blocks(text)
        for m in FILE.finditer(prose):
            target = m.group(1)
            if not (ROOT / target).exists():
                report.add(f"{rel}:{line_of(prose, m.start())}",
                           f"\\file{{{target}}} is not a path of the repository")
        for m in DECL.finditer(prose):
            decls.setdefault(m.group(1).strip(), f"{rel}:{line_of(prose, m.start())}")
        for start, end in math_spans(prose):
            inner = prose[start:end]
            for bad in (r"\decl{", r"\lean{", r"\file{"):
                if bad in inner:
                    report.add(f"{rel}:{line_of(prose, start)}",
                               f"{bad}...}} inside math mode breaks the environment")
    return decls, examples


def lean_slot():
    """Hold one of two slots, so that parallel runs do not all load Mathlib at once."""
    import fcntl
    import time
    locks = ROOT / ".lake" / "book-check-locks"
    locks.mkdir(parents=True, exist_ok=True)
    while True:
        for i in range(2):
            handle = open(locks / f"slot{i}.lock", "w")
            try:
                fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
                return handle
            except OSError:
                handle.close()
        time.sleep(3)


def run_lean(source):
    slot = lean_slot()
    try:
        return _run_lean(source)
    finally:
        slot.close()


def _run_lean(source):
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=ROOT / ".lake",
                                     delete=False, encoding="utf-8") as handle:
        handle.write(source)
        name = handle.name
    try:
        result = subprocess.run(["lake", "env", "lean", name], cwd=ROOT,
                                capture_output=True, text=True)
    finally:
        Path(name).unlink(missing_ok=True)
    return result.returncode, result.stdout + result.stderr


HEADER = "import Mathlib\n" + "".join(f"import {lib}\n" for lib in LIBRARIES)
ERROR_LINE = re.compile(r"^[^\n]*?:(\d+):\d+: error(?:\([^)]*\))?: (.*)$", re.M)
# A `sorry` compiles with only a warning; an example must not contain one.
SORRY_LINE = re.compile(r"^[^\n]*?:(\d+):\d+: warning(?:\([^)]*\))?: "
                        r"(declaration uses .sorry.)$", re.M)


def check_exit(report, where, status, output, matched):
    """A Lean run that failed without a located error (killed, a lake or toolchain error) must not
    pass for a clean one."""
    if status != 0 and not matched:
        tail = " ".join(output.split())[-200:] or "no output"
        report.add(where, f"Lean exited with status {status} and no located error: {tail}")


def check_lean(report, decls, examples):
    names = sorted(decls)
    lines = [HEADER, f"open {OPENS}\n"]
    first = HEADER.count("\n") + 2
    line_to_name = {}
    for i, name in enumerate(names):
        line_to_name[first + i] = name
        lines.append(f"#check @{name}\n")
    status, output = run_lean("".join(lines))
    errors = list(ERROR_LINE.finditer(output))
    for m in errors:
        line = int(m.group(1))
        name = line_to_name.get(line)
        if name is None:
            report.add("(declaration check)", f"unexpected Lean error: {m.group(2)[:200]}")
        else:
            report.add(decls[name], f"\\decl{{{name}}} does not resolve: {m.group(2)[:160]}")
    check_exit(report, "(declaration check)", status, output, errors)
    if examples:
        body = [HEADER, "open FiniteFree\n"]
        line_to_example = {}
        line = HEADER.count("\n") + 2
        for i, (where, code) in enumerate(examples):
            body.append(f"namespace BookExample{i}\n")
            line += 1
            count = code.strip("\n").count("\n") + 1
            for k in range(count):
                line_to_example[line + k] = where
            body.append(code.strip("\n") + "\n")
            line += count
            body.append(f"end BookExample{i}\n")
            line += 1
        status, output = run_lean("".join(body))
        errors = list(ERROR_LINE.finditer(output)) + list(SORRY_LINE.finditer(output))
        for m in errors:
            where = line_to_example.get(int(m.group(1)), "(example check)")
            report.add(where, f"leanexample does not compile: {m.group(2)[:200]}")
        check_exit(report, "(example check)", status, output, errors)
    return len(names)


def main():
    report = Report()
    decls, examples = check_static(report)
    checked = None
    if "--lean" in sys.argv[1:]:
        checked = check_lean(report, decls, examples)
    if report.problems:
        print("check-lean: problems found:")
        for problem in report.problems:
            print("  " + problem)
        return 1
    summary = f"check-lean: {len(sources())} files, excerpts and file paths agree with the repository"
    if checked is not None:
        summary += f"; {checked} declarations resolve and {len(examples)} examples compile"
    print(summary + ".")
    return 0


if __name__ == "__main__":
    sys.exit(main())
