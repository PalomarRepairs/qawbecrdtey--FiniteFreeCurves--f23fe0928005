#!/usr/bin/env python3
"""Regenerate Appendix A's statement map from the `alignment` of formalization.yaml.

Writes papers/chapter-A/section-1/subsection-1.tex (the paper) and section-2/subsection-1.tex
(the literature).  The Book column comes from the table BOOK below (alignment `source` ->
labels): a new or reworded alignment entry needs its line there.  Run after changing `alignment`:
    python3 papers/tools/gen-statement-map.py
With --check (run by `make`) nothing is written: the exit status is 1 if a table is stale.
tools/check-formalization-yaml.py checks the result against formalization.yaml.
"""
import re, sys, yaml, os
from pathlib import Path
ROOT = str(Path(__file__).resolve().parent.parent.parent)
d = yaml.safe_load(open(f"{ROOT}/formalization.yaml", encoding="utf-8"))
st = d["alignment"]["statements"]
BOOK = {
    'Paper eqs. (1)–(2): score, Fisher information, entropy, entropy power':
        'def:score,def:score-fisher,def:score-entropy',
    'Paper eqs. (3)–(4): the Stam and entropy-power inequalities':
        'thm:stam,thm:equality-epi',
    'Paper eqs. (5), (26)–(27): the Hermite polynomials, their semigroup law and score':
        'def:hermite-poly,thm:hermite-semigroup,prop:hermite-score',
    'Paper eqs. (7), (28): the ternary form h_w and the curve C_w':
        'def:curve-hw,def:curve-Cw',
    'Paper eq. (20): the coefficient formula':
        'def:conv',
    'Paper eq. (21): the variance':
        'def:poly-variance',
    'Paper eq. (22): the root map and its Jacobian':
        'def:rootmap,def:rootmap-jacobian',
    'Paper Lemma 2.1: the permutation formula':
        'thm:conv-perm',
    'Paper eqs. (24)–(25): the separately centered space and score transport':
        'def:rootmap-V,thm:rootmap-transport',
    'Paper Theorem 1.1, eq. (9): the determinantal pencil':
        'thm:defect',
    'Paper Theorem 1.1, eqs. (10) and (34): the defect identity and the splitting criterion':
        'thm:defect,thm:defect-zero',
    'Paper Example 3.1, eqs. (35)–(36): the quadratic pencil':
        'ex:defect-quadratic',
    'Paper Corollary 3.2: the matrix Stam inequality':
        'cor:defect-stam',
    'Paper Lemma 3.3: the collision parameter is unique':
        'lem:split-collision',
    'Paper Lemma 3.4: rigidity':
        'lem:split-rigidity',
    'Paper Theorem 1.2, eqs. (11)–(12): the split classification and the split locus':
        'thm:split,prop:split-dim',
    'Paper Corollary 1.3, eq. (13): the unit singular direction':
        'cor:split-singular',
    'Paper Remark 1.4: both simplicity hypotheses are needed':
        'sec:split-thm',
    'Paper Proposition 4.1: equality in the weighted score contraction':
        'prop:equality-weighted',
    'Paper Theorem 1.5: Hermite equality, Stam half':
        'thm:equality-stam',
    'Paper eq. (53), Corollary 4.2: the weighted Fisher information':
        'cor:equality-fisher',
    "Paper eq. (55): de Bruijn's identity":
        'prop:equality-debruijn',
    'Paper eq. (56), Theorem 4.3: entropy concavity and its equality case':
        'thm:equality-concavity',
    'Paper Theorem 4.4 and Theorem 1.5: Hermite equality, entropy-power half, and the agreement of the two':
        'thm:equality-epi,thm:equality-main',
    'Paper eqs. (64)–(65): the frozen operator':
        'def:conv-frozen',
    'Paper Theorem 5.1: the one-sided Jacobian is positive and doubly stochastic':
        'thm:contraction-positive',
    'Paper Theorem 5.2: strict score monotonicity':
        'thm:contraction-score',
    'Paper Theorem 5.3: strict transport':
        'thm:contraction-transport',
    'Paper Example 5.4: the repeated-root factor':
        'ex:contraction-mixing',
    'Paper Theorem 6.1: the tangent convolution':
        'thm:tangent-conv',
    'Paper Lemma 6.2: the tangent polynomial is simple':
        'lem:tangent-simple',
    'Paper Proposition 6.3: the discriminant at a collision':
        'prop:tangent-disc',
    'Paper Corollary 6.4: information localization':
        'cor:tangent-info',
    'Paper Example 6.5: a double collision':
        'ex:tangent-double',
    'Paper Theorem 7.1 (Theorem 1.6): ordinary real singularities, in at most one fiber':
        'thm:geometry-ordinary',
    'Paper Theorem 7.2 (Theorem 1.6), eq. (16): the arrangement Σ_r':
        'thm:geometry-arrangement',
    'Paper Example 7.3: a reducible curve with no real singularity':
        'ex:geometry-reducible',
    'Paper Theorem 7.4: the real covering':
        'thm:geometry-covering',
    'Paper Corollary 7.5: realization':
        'sec:geometry-covering',
    'Paper Corollary 7.6: two blocks':
        'sec:geometry-covering',
    'Paper Corollary 7.7: the discriminant gap':
        'cor:geometry-disc',
    'Paper eqs. (93)–(97): the collision proportion ϑ':
        'sec:geometry-entropy',
    'Paper Corollary 7.8: the entropy criterion':
        'cor:geometry-entropy',
    'Paper eq. (100): the distance to the split locus':
        'sec:outlook-stability',
    'Paper Conjecture 8.1: stability':
        'conj:outlook-stability',
    'Paper eq. (102): stability in degree three, with the optimal constant':
        'thm:outlook-three',
    'Paper Questions 8.2–8.5':
        'sec:outlook-questions',
    'Paper eqs. (103)–(105): the Hermite coupling and its modes':
        'sec:outlook-coupling',
    'Paper eqs. (106)–(107): the coupling spectrum':
        'thm:outlook-coupling',
    'Paper Theorem A.1: an orthogonal eigenbasis; symmetric positive definite':
        'thm:outlook-coupling',
    'Paper eqs. (109)–(112): the heat operator, dilation, Gauss–Hermite quadrature':
        'sec:outlook-coupling',
    'Paper eqs. (113)–(114): the classical matrix A_n':
        'sec:outlook-coupling',
    'Paper Example A.2: four modes in degree four':
        'sec:outlook-coupling',
    'Paper eqs. (116)–(117): the normalized root manifold and T_n':
        'sec:outlook-convergence',
    'Paper eqs. (118)–(119): finite free cumulants':
        'sec:outlook-convergence',
    'Paper eqs. (120)–(121), Proposition B.1: the linearization':
        'sec:outlook-convergence',
    'Paper eqs. (122)–(125), Theorem B.2: nonlinear local contraction':
        'thm:outlook-contraction',
    'Paper eq. (126), Corollary B.3: the exact dyadic rate':
        'sec:outlook-convergence',
    'Paper Appendix C: Propositions C.1–C.2, Example C.3':
        'sec:outlook-questions',
    'Walsh: finite free convolution preserves real-rootedness':
        'thm:walsh',
    'Fujie, the atom theorem, part (ii)':
        'thm:fujie',
    'Fujie, the atom theorem, part (i)':
        'thm:conv-mult-add',
    'Helton–Vinnikov: the real symmetric determinantal representation':
        'thm:hv,thm:hv-main',
    'Hanselka (thesis), Theorem 2.4: the Hermitian case, and the Hermitian Helton–Vinnikov theorem':
        'thm:hv-herm,thm:hv-hermitian',
    'Hanselka, Theorem 1':
        'thm:hv-hanselka,thm:hv-main',
    "Hanselka, Lemma 2.1 (Bender's lemma)":
        'lem:hv-bender',
    "Hanselka, Corollary 3.1 (Sylvester's theorem for the trace form)":
        'thm:hv-sylvester',
    'Hanselka, Lemma 3.3':
        'lem:hv-laurentsplit',
    'Hanselka, Lemma 3.4':
        'lem:hv-realsplit',
    'Hanselka, Corollary 3.5':
        'cor:hv-unramified',
    'Hanselka, Theorem 4.1':
        'thm:ff-divisible,cor:ff-divisible-classgroup,thm:hv-divisible-used',
    'Hanselka, Corollary 4.2':
        'cor:hv-narrow',
    "Knus, VII §2 (Djoković): Harder's theorem":
        'thm:hv-harder',
    'The Newton–Puiseux theorem, over power and Laurent series':
        'thm:hv-puiseux',
    'Stichtenoth I.4.11: a principal divisor has degree zero':
        'thm:ff-degree-zero',
    "Stichtenoth I.4.14–I.4.17: the genus, Riemann's inequality and Riemann's theorem":
        'def:ff-genus,thm:ff-riemann',
    'Stichtenoth I.5.4: the index of speciality':
        'thm:ff-rr-speciality',
    'Stichtenoth §I.5: ℓ(D) = deg D + 1 - g for deg D ≥ 2g - 1':
        'thm:ff-rr',
}
STATUS = {"proved": "proved", "defined": "defined", "partial": "in part", "stated": "stated",
          "remark": "remark", "not-formalized": "not formalized"}

def tex(s):
    s = s.replace("–", "--").replace("—", "---")
    out = []
    for part in re.split(r"(`[^`]*`)", s):
        if part.startswith("`") and part.endswith("`") and len(part) > 1:
            out.append(r"\lean{" + part[1:-1] + "}")
        else:
            part = part.replace("&", r"\&").replace("%", r"\%").replace("#", r"\#")
            # math-ish bits
            part = re.sub(r"\bh_w\b", r"$h_w$", part)
            part = re.sub(r"\bC_w\b", r"$C_w$", part)
            part = part.replace("Σ_r", r"$\Sigma_r$").replace("ϑ", r"$\vartheta$")
            part = part.replace("A_n", r"$A_n$").replace("T_n", r"$T_n$")
            part = part.replace("ℓ(D) = deg D + 1 - g for deg D ≥ 2g - 1",
                                r"$\ell(D) = \deg D + 1 - g$ for $\deg D \ge 2g - 1$")
            pieces = re.split(r"(\$[^$]*\$)", part)
            part = "".join(q if q.startswith("$") else q.replace("_", r"\_") for q in pieces)
            out.append(part)
    return "".join(out)

def short(name):
    return name[len("FiniteFree."):] if name.startswith("FiniteFree.") else name

def rows(indices):
    r = []
    for i in indices:
        e = st[i]
        src = e["source"]
        src = re.sub(r"^Paper ", "", src)
        lean = e.get("lean", [])
        lean = lean if isinstance(lean, list) else [lean]
        leancol = ", ".join(r"\decl{%s}" % short(x) for x in lean) or "---"
        if e["source"] not in BOOK:
            raise SystemExit(f"no book label for alignment entry {e['source']!r}: add it to BOOK")
        book = r"\cref{%s}" % BOOK[e["source"]]
        status = STATUS.get(e.get("status", ""), e.get("status", ""))
        r.append(r"%s & %s & %s & %s \\" % (tex(src), book, leancol, status))
    return r

HEAD = [r"\begingroup\small",
        r"\begin{longtable}{@{}>{\raggedright\arraybackslash}p{4.6cm}>{\raggedright\arraybackslash}p{2.6cm}>{\raggedright\arraybackslash}p{5.9cm}>{\raggedright\arraybackslash}p{1.3cm}@{}}",
        r"\toprule Statement & Book & Lean & Status \\ \midrule \endhead"]
TAIL = [r"\bottomrule", r"\end{longtable}", r"\endgroup", ""]
paper = [i for i in range(len(st)) if st[i]["source"].startswith("Paper")]
lit = [i for i in range(len(st)) if not st[i]["source"].startswith("Paper")]
tables = {
    f"{ROOT}/papers/chapter-A/section-1/subsection-1.tex": "\n".join(
        [r"\subsection{Numbered statements, equations and questions}\label{ssec:map-paper-table}",
         "", "% Generated from the `alignment` of formalization.yaml; tools/check-formalization-yaml.py",
         "% checks that every declaration named here is listed there.", ""]
        + HEAD + rows(paper) + TAIL),
    f"{ROOT}/papers/chapter-A/section-2/subsection-1.tex": "\n".join(
        [r"\subsection{Theorems from the literature}\label{ssec:map-literature-table}", "",
         "% Generated from the `alignment` of formalization.yaml.", ""] + HEAD + rows(lit) + TAIL),
}
if "--check" in sys.argv[1:]:
    stale = [path for path, text in tables.items()
             if not os.path.isfile(path) or open(path, encoding="utf-8").read() != text]
    for path in stale:
        print(f"gen-statement-map: {os.path.relpath(path, ROOT)} is stale; "
              "run python3 papers/tools/gen-statement-map.py")
    if not stale:
        print("gen-statement-map: Appendix A agrees with formalization.yaml.")
    sys.exit(1 if stale else 0)
for path, text in tables.items():
    os.makedirs(os.path.dirname(path), exist_ok=True)
    open(path, "w", encoding="utf-8").write(text)
print(len(paper), len(lit))
