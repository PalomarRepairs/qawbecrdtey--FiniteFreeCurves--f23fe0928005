# Session 2026-10-23 18:15 UTC — fix notes in the paper's TeX source

## Prompt

> I provide you the original source of the paper under `papers/original`. Do not touch
> `main.tex`, but instead only touch `main-edit.tex`. The goal is to explicitly show where I should
> fix in order to remove errors in the paper. Please create a small note box which is
> heterogeneous to the paper (so that I can catch where the problem is), containing explanation
> of how it should be fixed.

`papers/original/` (untracked) held `main.tex`, an identical copy `main-edit1.tex` (there is no
`main-edit.tex`), `references.bib` and `figures/`. Asked in plan mode, the user chose: the four
imprecisions the formalization found **plus a full proofread**; edit `main-edit1.tex`; write this
record.

## Outcome

* `papers/original/main-edit1.tex` carries **32 numbered notes** (orange-framed, sans-serif
  `tcolorbox`es on yellow, nothing like the paper's style), an index box after `\maketitle`
  listing each note with its page, the offending words in orange (`\fixhl{…}`), and superscript
  `[Fix n]` tags (`\fixref{…}`) at further places a note covers. Every addition is either a line
  block fenced by `%FIX>` … `%FIX<` or one of the macros `\fixhl`, `\fixon`, `\fixref`; no word of
  the paper was deleted or reworded.
* Checks: `main.tex` unchanged (sha256 `dc414bd0…` before and after). Stripping the annotations
  from `main-edit1.tex` gives `main.tex` byte for byte (scratch script `strip_fixes.py`).
  `latexmk -pdf` of both files into the scratchpad: no error, no undefined reference or citation;
  `main-edit1.pdf` 50 pages (`main.pdf` 47). The only overfull lines are the original two (4 pt at
  the proof of Lemma 3.3, 38 pt at the `λ_ℓ` formula in §6.2, the latter now a note). Pages 1–3,
  8, 14, 21 and 28 rendered and looked at. `python3 tools/check-formalization-yaml.py`: OK (no
  Lean, book or `formalization.yaml` change).
* Nothing else in the repository changed; nothing committed.

## The notes

**Corrections (the formalization's audit, `records/20260929_052737`; book App. B):** 7 boxes for
the four items. Eq. (4) displayed without hypotheses (Fix 1; tags at the `N_n = 0` convention
and the boundary remark after Thm 1.5; recommended fix: say (4) is proved for simple roots and
extends by continuity, `N_n(P_α) = ∏|α_i−α_j|^{4/(n(n−1))}` being continuous). Dilation `c_*`
defined for `c > 0` but used at `c = 0` (Fix 5 at the definition, Fix 15 at (56)–(58) and "At
t = 0 …"; fix: `0_*f = x^n`, i.e. `c_*f = Σ c^{n−k} f_k x^k`). Fujie's recalled form omits
real-rootedness (Fix 11, with the counterexample `(x²+1) ⊞₂ (x²−1) = x²` recomputed from eq.
(20)). "Trivial" undefined and "atom" in two senses (Fix 12 with a defining sentence; Fixes 19,
21 reword the two output-sense uses; tags at the eight input-sense uses).

**Proofreading (new in this session):** the theorem appears under four names ("Fujie's atom /
multiplicity / regularity theorem", "the collision multiplicity theorem"; folded into Fix 12).
Typos: "maening" (§5), "The Homogeneity" (§7.3), the duplicated "For r_ℓ ≥ 2." (§6.2), the garbled
"This is impossible. it is nonzero …" (proof of Lemma 3.3), "thatmotivated" in the commented-out
acknowledgements. Grammar: "between … to" (§1.4), "where for a centered root configuration"
(§1.1), the mixed direct/indirect question opening §5, "where after removing" (§7.1), the
run-on sentences after Thm 7.2. Punctuation: six comma splices or missing semicolons, the
"multiset meaning" parse (§1.3), a sentence fragment (§7.3), sentences inside a parenthesis (Ex.
6.5). Wording: "is on", "which two lines" (proof of Lemma 3.4), "which is the point that",
"is saying if". Layout: the 38 pt overfull `λ_ℓ` formula. Style (optional): the `2/(n−1)`
normalization remark made twice after Cor. 6.4. A source-only comment notes the duplicated
`\hypersetup`.

Not boxed, judged acceptable style: "rate with which", "Either …" lists elsewhere, `\eqref`
inside `\( \)` at the proof of Cor. 6.4 (renders identically), Unicode apostrophes in §5,
`Bercher12` in `references.bib` never cited (bibtex drops it), the two Fujie citation ranges
("Propositions 3.6 and 3.8" vs "3.6–3.8"; not checkable without Fujie's paper).

**Mathematics re-checked by hand while proofreading** (no error found, consistent with the
audit): Φ(Ȟ_n) = 1 and Var = 1; eq. (21)'s permutation identity; the dimension count
`2n − C(n,2)` and excess `C(n−2,2)`; the degree-two pencil of Ex. 3.1 and Figure 1's velocities;
Cor 3.2's normalization; the radial pairing; the de Bruijn derivative (60); T_q and eq. (32);
Ex. 5.4's cubic (roots, weights (1,16,4)/21, score 1/14); Thm 6.1's constant `c_tan`; Ex. 6.5
(Q = z² − 7/3, c_tan = −2, h_ε, branches, Disc(h_ε) = (4/3)ε²(375ε⁴+264ε²+112) by the cubic
discriminant formula, Φ_3 and K = 1/14); the covering permutations of §1.3 and §7.2 and the
rotation in Cor. 7.6; Ex. 7.3; the c₃ = 1/2 computation of §8; App. A's modes and the degree-four
example; App. B's cumulant normalization and contraction constants; Ex. C.2's deficits. `sympy`
is not installed; discriminants were expanded by hand.

## Dead ends

* amsart has no `\@dotsep`, which tcolorbox's list entries (`\@dottedtocline`) use: "Undefined
  control sequence" while reading the `.fixes` file. Fixed with `\providecommand*{\@dotsep}{4.5}`
  in the fenced preamble block. amsart's `\@starttoc` takes a second argument (the heading), so
  tcolorbox's `\tcblistof` cannot be used; `\listoffixes` calls `\@starttoc{fixes}{\contentsname}`
  with `\contentsname` redefined locally (no `.toc` entry is written).
* A `[Fix n]` tag right after "Fujie's multiplicity theorem~\cite{Fujie26}" turned the original
  4 pt overfull line into 35 pt; the tag moved to the end of that sentence.
* The first edit script would have matched "Fujie's regularity theorem" inside a box it had just
  inserted; targets are now checked for exactly one occurrence at the moment they are applied.

## Open `sorry`s

None (no Lean file touched).

## Follow-up prompt

> I don't want it to have something like 'blah blah; yada yada'.

Asked, the user settled two points. The rule covers my notes only, so the paper's own four
semicolon sentences (l.328, 1379, 2732, 2974 of `main.tex`) get no note. Colons and dashes that
join clauses count as well. A colon stays only right before a quoted replacement ("Write:",
"insert:", "Begin:", "add:").

**Done.** In `main-edit1.tex`, 37 places inside the fenced blocks were rewritten as separate
sentences or with a conjunction. These were 17 semicolons, 2 em-dashes and the clause-joining
colons. Six punctuation fixes had recommended a semicolon (Fixes 4, 7, 8, 30, 32 and the run-on
fix 27), and they now recommend a full stop. Fix 4 is renamed "Run-on sentence". Box titles no
longer read "Fix 11: Correction: …". They use a middle-dot separator, `\fixsep`, defined in the
fenced preamble with `\DeclareRobustCommand`, and read "Fix 11 · Correction · The recalled
form …". The scratch script `split_joins.py` made the changes, with every target asserted unique.

**Checks.** A scan of all 35 fenced blocks finds no `;`, no `---` and no colon other than before a
quoted replacement. Stripping the annotations still gives `main.tex` byte for byte, and `main.tex`
is unchanged. The build has no error and no warning, and only the original two overfull lines
remain. Pages 3 and 34 were rendered and read.

## Follow-up prompt (2026-10-25)

> I made some changes based on your suggestions to `main-edit.tex`. So `main.tex` is the original,
> `main-edit1.tex` is the one with your suggestion, and `main-edit.tex` is what I have modified.
> Please check them, and give some suggestions, find more places to fix if there are any, and
> finally create `main-edit2.tex` similarly to that of `main-edit1.tex`. Please do not modify in a
> way that it changes the meaning of the original intention.

`main-edit.tex` is the user's copy of `main-edit1.tex` with the paper's text rewritten at 20
places. Six note blocks are marked `%FIX>CHECK` (Fixes 3, 4, 7, 8, 9, 17) and one `%FIX>REMOVE`
(Fix 10). The marker lines still start with `%FIX>`, so `strip_fixes.py` handles them.

**Review of the user's edits (numbers of `main-edit1.tex`).** Fixes 3, 4, 7, 8, 9, 16, 17, 18,
20, 24, 26, 28, 30, 31 and 32 are applied correctly, which covers every `CHECK`. Four edits need
more work. Fix 27 lost the full stop after `\Cref{thm:intro-real-geometry}`, and the rest of that
passage was not changed. Fix 22 writes the λ_ℓ formula with `\epsilon` (ϵ) instead of `\eps` (ε),
and `\epsilon` already names ε_t in §4.2 and the perturbation in App. A. The formula no longer
overflows, but its inline fraction is small. Fix 14 changed "their" to "the" without saying which
two lines. Fix 13 still uses `i,j` without introducing them. Fixes 25 and 29 are acceptable and
got optional refinements. Fixes 1, 2, 5, 6, 11, 12, 15, 19, 21 and 23 were not applied and carry
over. Fix 10 is dropped as marked.

**Second proofreading pass.** Three Explore agents read lines 163–988, 989–2160 and 2161–3441 of
`main-edit.tex` and reported 20, 24 and 19 items. Every item was checked against the source.
About 40 places were kept. They include a hard-coded "Theorem 1.2", "Garza--Vargas" (one person,
a hyphen in `references.bib`) at four places, "Helton-Vinnikov" in the abstract, "the tangent
polynomial" used before its definition, and the weighted Fisher inequality said to "force" equal
variance. Others are the letters of Cor. 4.2, `M` and `K` reused in §6, `\mathbf1` against `\one`,
two blank lines before displays (a scan found no others), an unreferenced figure label, "colour",
`R_0` attributed to the wrong equation, and nine missing commas before a second main clause.
Rejected items are listed in the plan with reasons (style only, clear in context, or declined in
round 1, such as "rate with which"). No item is a mathematical error. The agents rechecked the
worked examples (Ex. 3.1, 5.4, 6.5, 7.3, the covering permutations, c₃ = 1/2, App. A–C) and found
them right.

**Outcome.** `papers/original/main-edit2.tex` (new, built by `scratchpad/apply_fixes3.py` from a
copy of `main-edit.tex`) has 48 notes. 32 are new (three of them grouped, with `[Fix n]` tags at
the other places), 4 revise an edit of the user, 2 refine one optionally, and 10 carry over. Every note starts with its status,
which is one of "New.", "Open since main-edit1 (Fix n).", "Your edit, revised" or "optional
refinement". `\fixhl` and `\fixref` are now `\DeclareRobustCommand`s so they work in a caption.
The index box lists the closed notes.

**Checks.** Stripping the annotations from `main-edit2.tex` gives the stripped `main-edit.tex`
byte for byte, so no word of the user's text changed. `main.tex`, `main-edit.tex` and
`main-edit1.tex` have unchanged hashes. `main-edit2.pdf` has 53 pages, no error, no undefined
reference, and only the original 4 pt overfull line. `main-edit.tex` itself also builds with only
that line. A scan of every fenced block finds no `;`, no `---` and no colon outside a quoted
replacement. Pages 1–3, 7, 19, 30, 35, 37 and 42 were rendered and read. One wording was fixed
after looking at page 30. Nothing was committed.

## Follow-up prompt (2026-10-25, second)

> I brought my fix in `main-edit.tex` based on your second edit suggestion in `main-edit2.tex`.
> Could you please check if the fixes are fine? If so, please create a new .tex file
> `main-edit3.tex`, but this time don't add a new suggestion, but instead remove suggestions
> corresponding to those which are fixed.

**What changed in `main-edit.tex`.** The diff against `main-edit2.tex` touches 17 notes. 15
blocks are marked `%FIX>CHECK`, and one of them holds notes 45 and 46. Note 12 was fixed without a
mark.

**Review (numbers of `main-edit2.pdf`).** Notes 7, 9, 10, 11, 12, 14, 15, 18, 40, 41, 42, 43, 45
and 46 are applied correctly, so they are closed. The optional second point of note 18 was not
taken. Since the block is marked CHECK, the note is closed anyway. Three edits are not done.
- Note 19 is back to the original wording, "Two output lines intersect because their slopes are
  not all equal".
- Note 39 is half done. The full stop and the first run-on are fixed, but the sentence "…over
  \(\R\) where the locus … and it says … and …" is unchanged.
- Note 44's new text, "a singular point of the curve which is an intersection of distinct
  components included", does not parse, and it narrows the meaning to intersection points.

**Outcome.** `papers/original/main-edit3.tex` (new, built by `scratchpad/apply_fixes4.py` from a
copy of `main-edit.tex`) has 34 notes and adds none.
- The 14 closed notes are deleted.
- Notes 19, 39 and 44 keep their suggestions, with the text brought up to date and the status
  "Still open after your edit (main-edit2, note n)". The \fixhl highlight is back on the words of
  notes 19 and 44. Note 39 now covers only the remaining sentence. Note 44 is no longer marked
  optional, and it adds a form close to the user's wording ("which may be an intersection of
  distinct components").
- `\fixnew` now prints "Open since main-edit2", so the 31 untouched notes have the same source as
  in `main-edit2.tex`. Note 5 got `\raggedright`, because the longer status stretched its first
  line.
- The index box lists the closed notes.

**Checks.**
- Stripping `main-edit3.tex` gives the stripped `main-edit.tex` byte for byte.
- The four existing files have unchanged hashes.
- `main-edit.tex` and `main-edit3.tex` build with no error and no undefined reference. The only
  overfull line is the original 4 pt one.
- The note list has 34 entries.
- The punctuation scan reports 0 flags.
- Pages 1, 5, 17, 36 and 39 of `main-edit3.pdf` were rendered and read.
- Nothing was committed.

## Follow-up prompt (2026-10-25, third)

> I brought my fix in `main-edit.tex` based on your third edit suggestion in `main-edit3.tex`.
> Could you please check if the fixes are fine? If so, please create a new .tex file
> `main-edit4.tex`. Don't add new suggestions, but instead remove suggestions corresponding to
> those which are fixed.

The user also asked, while the plan was being approved, whether the note numbers are regenerated.
They are. The tcolorbox counter numbers the notes at build time. Only the status lines (the note's
number in `main-edit3`) and the index box (closed notes) carry fixed numbers.

**Review.** The user marked 21 blocks CHECK (22 notes), note 8 `CHECK-REFERENCE`, and notes 18, 26
and 34 REMOVE. The diff from `main-edit3.tex` touches only these 26 notes. Note numbers below are
those of `main-edit3.pdf`.
- Correct, closed: 1, 2, 4, 5, 11, 12, 16, 22, 23, 24, 25, 28, 29, 30 and 32. Three of them
  differ from the suggested wording but are fine. Note 22 kept the inline formula (now with
  `\eps`). Note 23 dropped the comma without adding "namely". Note 25 used "the localization,
  where …".
- Note 8 was checked against `Fujie.pdf`. Prop. 3.6 is the multiplicity, Prop. 3.7 the CDF
  identity, Prop. 3.8 the simplicity of non-trivial roots, and Theorem 1.1 collects all three.
  So "Theorem 1.1 and Propositions 3.6--3.8" (related work) and "Propositions 3.6 and 3.8"
  (introduction, §2) are all right. The note is closed.
- Removed as marked: 18, 26 and 34.
- Still open (7):
  - 6: the figure caption still lacks its comma.
  - 13: "The remaining questions … fixes" has a plural subject and a singular verb.
  - 14: \(\alpha,\beta\) are still not introduced.
  - 17: the second blank line is still there.
  - 20: the edit wrote "exactly \(M',K'\)", but \(M',K'\) are undefined.
  - 27: the comma after "collision parameter" was lost.
  - 31: "and it says" was kept.

**Outcome.** `papers/original/main-edit4.tex` (new) is built by `scratchpad/apply_fixes5.py` from
a copy of `main-edit.tex`. It has 15 notes and adds none.
- The seven open notes have status "Still open after your edit (main-edit3, note n)".
- `\fixrevised` and `\fixoptional`, now unused, are deleted.
- The index box lists what was closed and why.
- The renumbering is 3→1, 6→2, 7→3, 9→4, 10→5, 13→6, 14→7, 15→8, 17→9, 19→10, 20→11, 21→12, 27→13,
  31→14 and 33→15.

**Checks.**
- Stripping `main-edit4.tex` gives the stripped `main-edit.tex` byte for byte.
- The five existing files have unchanged hashes.
- Both files build with no error and no undefined reference. The only overfull line is the
  original 4 pt one.
- `main-edit4.pdf` has 50 pages. Its note list has 15 entries.
- The punctuation scan reports 0 flags.
- Pages 1, 6, 18, 19, 22, 27, 31 and 34 were rendered and read.
- Nothing was committed.

## Follow-up prompt (2026-10-25, fourth)

> For fix 6, does the suggested fix have the same meaning as the original (main.tex)?

Fix 6 of `main-edit4.pdf` is the sentence "The remaining questions of which weights, which
normalizations, and how to cross from Fisher information to entropy do fix the relation between
the two Hermite scales." (`main.tex`, §4). Both suggested forms keep its meaning.
- The three questions are the same.
- "Their answers fix" says outright what "the questions do fix" can only mean.
- Only the emphatic "do" is lost. The answer offered to put it back ("Their answers do fix …").

No file was changed.

## Follow-up prompt (2026-10-25, fifth)

> I brought my fix in `main-edit.tex` based on your third edit suggestion in `main-edit4.tex`.
> Could you please check if the fixes are fine? If so, please create a new .tex file
> `main-edit5.tex`. Don't add new suggestions, but instead remove suggestions corresponding to
> those which are fixed. Also, as I'm now planning to ask another person to look at your
> reviews, please remove some extra notes like 'existed from fix 1', or something like that.

**Review.** The user marked Fixes 2, 6, 9, 11 and 14 CHECK. The diff from `main-edit4.tex` shows
one more edit with no marker, Fix 13. Note numbers below are those of `main-edit4.pdf`.
- All six are correct and closed.
  - 2: the caption comma is in.
  - 6: "The remaining questions are which weights and normalizations to use and how to cross from
    Fisher information to entropy, and their answers fix the relation …". The meaning is the
    original one, without the emphatic "do".
  - 9: the second blank line is gone.
  - 11: "exactly \(m',k'\)".
  - 13: the comma after "collision parameter" is back.
  - 14: "and says nothing".
- The user had already removed the highlights and tags of these notes.
- Open, unchanged (9): 1, 3, 4, 5, 7, 8, 10, 12 and 15.

**History removed.** The review will now go to another reader, so the notes must read on their own.
- The status macros `\fixnew`, `\fixopen` and `\fixagain` are gone, with their definitions.
- Old Fix 7 lost its "now speaks of … still works" wording. Its suggestion is unchanged.
- The index box no longer lists closed notes or statuses. It says what orange text and tags mean,
  what Correction notes are, and that the other notes are proofreading suggestions.
- The provenance lines of the Correction notes ("Found by the Lean formalization … Book, ch. N")
  are content and stay.

**Outcome.** `papers/original/main-edit5.tex` (new) is built by `scratchpad/apply_fixes6.py` from a
copy of `main-edit.tex`. It has 9 notes and adds none. The renumbering is 1→1, 3→2, 4→3, 5→4, 7→5,
8→6, 10→7, 12→8 and 15→9.

**Checks.**
- Stripping `main-edit5.tex` gives the stripped `main-edit.tex` byte for byte.
- The six existing files have unchanged hashes.
- Both files build with no error and no undefined reference. The only overfull line is the
  original 4 pt one.
- `main-edit5.pdf` has 49 pages. Its note list has 9 entries.
- Neither the source nor the PDF text contains "main-edit", "Open since", "Still open" or "your".
- The punctuation scan reports 0 flags.
- Pages 1, 19 and 43 were rendered and read.
- Nothing was committed.
