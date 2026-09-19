# Build the book.  `make` produces main.pdf; `make clean` removes everything `make` generated.
# Requires LuaLaTeX (Unicode in the Lean listings), biber, and latexmk.

LATEXMK := latexmk
MAIN    := main
SOURCES := $(MAIN).tex preamble.tex refs.bib $(wildcard chapter-*/*.tex chapter-*/*/*.tex)

.PHONY: all clean check-listings check-glyphs check-overflow

all: $(MAIN).pdf

# Three guards run on every build, because all three failures they catch are silent.
#
# check-listings runs first: a Unicode character `listings` cannot place is typeset out of order
# with no warning of any kind.  See the comment above \lstuniRange in preamble.tex.
#
# check-glyphs runs after the build: a character with no glyph in the mono font is *dropped*
# from the PDF.
# LuaTeX does report it, as "Missing character" in main.log, but only as a warning, so the build
# would otherwise succeed with the character simply absent.  This bites inside \lean{} and
# \file{} in particular: they are \path, and \path does not go through luaotfload's font
# fallback, so a character DejaVu Sans Mono lacks vanishes there even though the same character
# typesets correctly inside an lstlisting.
#
# check-overflow runs after the build too: a box that does not fit is clipped silently.  An overfull
# \hbox only sticks into the margin, which one can see; an overfull \vbox -- a `tabular` longer
# than a page, say -- runs off the bottom of the page, and the rows below the fold are simply
# absent from the PDF.  That is how the file tables of Appendix A.1.3 lost their last rows for
# several sessions (found in records/20260917_180012).  Any table that can grow should be a
# `longtable`, which breaks across pages.
$(MAIN).pdf: $(SOURCES)
	python3 tools/check-listings.py
	$(LATEXMK) -pdf -lualatex -interaction=nonstopmode -bibtex $(MAIN).tex
	@$(MAKE) --no-print-directory check-glyphs
	@$(MAKE) --no-print-directory check-overflow

check-listings:
	python3 tools/check-listings.py

# Fail on any character LuaTeX had to drop.  Reads the log of the last build.
check-glyphs:
	@if [ ! -f $(MAIN).log ]; then \
	  echo "check-glyphs: no $(MAIN).log; run make first" >&2; exit 2; fi
	@if grep -q "^Missing character:" $(MAIN).log; then \
	  echo "check-glyphs: characters dropped from $(MAIN).pdf (no glyph in the font):" >&2; \
	  grep "^Missing character:" $(MAIN).log | sort -u >&2; \
	  echo "Inside \\lean{} or \\file{} use a character DejaVu Sans Mono has, or show the code" >&2; \
	  echo "in an lstlisting, which does reach the latinmodern-math fallback." >&2; \
	  exit 1; fi
	@echo "check-glyphs: every character reached the PDF."

# Fail on any page whose content ran off the bottom.  Reads the log of the last build.
check-overflow:
	@if [ ! -f $(MAIN).log ]; then \
	  echo "check-overflow: no $(MAIN).log; run make first" >&2; exit 2; fi
	@if grep -q "^Overfull .vbox" $(MAIN).log; then \
	  echo "check-overflow: content ran off the bottom of a page (overfull vbox):" >&2; \
	  grep -n "^Overfull .vbox" $(MAIN).log >&2; \
	  echo "A tabular longer than a page drops the rows below the fold; use longtable." >&2; \
	  exit 1; fi
	@echo "check-overflow: no page overflowed."

clean:
	$(LATEXMK) -C $(MAIN).tex
	rm -f $(MAIN).bbl $(MAIN).run.xml $(MAIN).bcf $(MAIN).blg build.log biber.log make.log
