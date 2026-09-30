# Build the book.  `make` produces main.pdf; `make clean` removes everything `make` generated.
# Requires LuaLaTeX (Unicode in the Lean listings), biber, makeindex, and latexmk.
# `make check-lean` checks the book against the built Lean library (run `lake build` first).
# `make old` builds the previous edition of the book, kept in old/ (old/main_old.pdf).

LATEXMK := latexmk
MAIN    := main
SOURCES := $(MAIN).tex preamble.tex refs.bib $(wildcard frontmatter/*.tex chapter-*/*.tex chapter-*/*/*.tex)

.PHONY: all clean old check-static check-generated check-lean check-listings check-voice \
	check-glyphs check-overflow check-hbox

# check-static and check-generated also read the Lean library and formalization.yaml, which are
# not prerequisites of main.pdf: they run on every `make`, even when main.pdf is up to date.
all: check-static check-generated $(MAIN).pdf

# Guards, all of them for failures that are otherwise silent (../.claude/rules/book-guards.md):
#
# before LuaLaTeX
#   check-listings  a Unicode character `listings` cannot place is typeset out of order.
#   check-static    a Lean excerpt that is not verbatim from the file it names, a \file{} that
#                   does not exist, a bare lstlisting, a \decl{}/\lean{}/\file{} inside math.
#   check-voice     prose narrating how the formalization was made instead of what it is.
#   check-generated Appendix A or C out of date with formalization.yaml or the module docstrings.
# after LuaLaTeX (they read main.log)
#   check-glyphs    a character with no glyph is dropped (inside \decl/\lean/\file above all:
#                   they are \path, which does not reach the font fallback).
#   check-overflow  an overfull \vbox runs off the bottom of the page (a tabular longer than a
#                   page loses its last rows; use longtable).
#   check-hbox      an overfull \hbox runs into the margin (a tcolorbox title bar clips it).
$(MAIN).pdf: $(SOURCES)
	python3 tools/check-listings.py
	python3 tools/check-lean.py
	python3 tools/check-voice.py
	$(LATEXMK) -pdf -lualatex -interaction=nonstopmode -bibtex $(MAIN).tex
	@$(MAKE) --no-print-directory check-glyphs
	@$(MAKE) --no-print-directory check-overflow
	@$(MAKE) --no-print-directory check-hbox

check-listings:
	python3 tools/check-listings.py

check-static:
	python3 tools/check-lean.py

check-voice:
	python3 tools/check-voice.py

check-generated:
	python3 tools/gen-statement-map.py --check
	python3 tools/gen-library-tables.py --check

# Resolves every \decl{} and compiles every leanexample against the built library.
check-lean:
	python3 tools/check-lean.py --lean

check-glyphs:
	@if [ ! -f $(MAIN).log ]; then \
	  echo "check-glyphs: no $(MAIN).log; run make first" >&2; exit 2; fi
	@if grep -q "^Missing character:" $(MAIN).log; then \
	  echo "check-glyphs: characters dropped from $(MAIN).pdf (no glyph in the font):" >&2; \
	  grep "^Missing character:" $(MAIN).log | sort -u >&2; \
	  echo "Inside \\decl{}, \\lean{} or \\file{} use a character DejaVu Sans Mono has, or show" >&2; \
	  echo "the code in a listing, which does reach the latinmodern-math fallback." >&2; \
	  exit 1; fi
	@echo "check-glyphs: every character reached the PDF."

check-overflow:
	@if [ ! -f $(MAIN).log ]; then \
	  echo "check-overflow: no $(MAIN).log; run make first" >&2; exit 2; fi
	@if grep -q "^Overfull .vbox" $(MAIN).log; then \
	  echo "check-overflow: content ran off the bottom of a page (overfull vbox):" >&2; \
	  grep -n "^Overfull .vbox" $(MAIN).log >&2; \
	  echo "A tabular longer than a page drops the rows below the fold; use longtable." >&2; \
	  exit 1; fi
	@echo "check-overflow: no page overflowed."

check-hbox:
	@if [ ! -f $(MAIN).log ]; then \
	  echo "check-hbox: no $(MAIN).log; run make first" >&2; exit 2; fi
	@if grep -q "^Overfull .hbox" $(MAIN).log; then \
	  echo "check-hbox: content ran into the right margin (overfull hbox):" >&2; \
	  grep -n -A2 "^Overfull .hbox" $(MAIN).log >&2; \
	  echo "A tcolorbox title bar clips what does not fit, so this can drop characters." >&2; \
	  echo "Fixes: shorten a box title; give a tabular p{} columns fitting 15.8cm; narrow a" >&2; \
	  echo "display's \\qquad or split it with gather*." >&2; \
	  exit 1; fi
	@echo "check-hbox: nothing ran into the margin."

# The previous edition, frozen in old/: built where it lives, with its own preamble and sources.
old:
	cd old && $(LATEXMK) -pdf -lualatex -interaction=nonstopmode -bibtex main_old.tex

clean:
	$(LATEXMK) -C $(MAIN).tex
	rm -f $(MAIN).bbl $(MAIN).run.xml $(MAIN).bcf $(MAIN).blg $(MAIN).departures $(MAIN).errata \
	  $(MAIN).listing decls.idx decls.ilg decls.ind terms.idx terms.ilg terms.ind \
	  build.log biber.log make.log
	cd old && $(LATEXMK) -C main_old.tex && rm -f main_old.bbl main_old.run.xml main_old.bcf main_old.blg
