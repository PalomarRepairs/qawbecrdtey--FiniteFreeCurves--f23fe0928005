# Build the book.  `make` produces main.pdf; `make clean` removes everything `make` generated.
# Requires LuaLaTeX (Unicode in the Lean listings), biber, and latexmk.

LATEXMK := latexmk
MAIN    := main
SOURCES := $(MAIN).tex preamble.tex refs.bib $(wildcard chapter-*/*.tex chapter-*/*/*.tex)

.PHONY: all clean

all: $(MAIN).pdf

$(MAIN).pdf: $(SOURCES)
	$(LATEXMK) -pdf -lualatex -interaction=nonstopmode -bibtex $(MAIN).tex

clean:
	$(LATEXMK) -C $(MAIN).tex
	rm -f $(MAIN).bbl $(MAIN).run.xml $(MAIN).bcf $(MAIN).blg build.log biber.log make.log
