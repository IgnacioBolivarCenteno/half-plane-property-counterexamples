# Counterexamples to the Rayleigh property for bicircular matroids and to the half-plane property for positroids of rank three

A. K. Tewari asked in 2024 ([arXiv:2402.06302](https://arxiv.org/abs/2402.06302), Problems 32 and 35) whether all bicircular
matroids are Rayleigh and have the half-plane property, and whether all positroids of rank three have the half-plane property.
The three answers are no. The paper is [note.pdf](note.pdf) (source [note.tex](note.tex), 8 pages).

**Bicircular matroids.** Take the vertices 0, 1, 2, 3, 4, three parallel edges between i and i+1 for i = 0, 1, 2, 3, a loop e at 2
and one edge f between 0 and 4. The bases of the bicircular matroid of this graph are the edge sets in which every component of the
graph on all five vertices has exactly one cycle. The numbers of bases that contain neither e nor f, only e, only f, and both are

```math
432,\quad 144,\quad 423,\quad 144,\qquad\text{and}\qquad 144\cdot 423 = 60912 < 62208 = 432\cdot 144 .
```

So e and f are positively correlated in a uniformly random basis. This matroid with 14 elements is not Rayleigh, and therefore does
not have the half-plane property. The paper gives the four numbers for m parallel edges in place of three (the inequality fails for
every m >= 3), an example with 13 elements, and one that comes from a simple graph with 15 vertices and 24 edges.

**Positroids of rank three.** The matroid of the 17 columns (1, t, max(0, t-8)^2), t = 1, ..., 17, is a positroid: eight points on a line
and nine free points. With the value s on the line and 1 elsewhere its basis generating polynomial is

```math
252s^2+288s+84 = 12\,(21s^2+24s+7),\qquad 24^2-4\cdot 21\cdot 7=-12<0,
```

so it has a zero that is not real, and the half-plane property fails. More generally, m >= 3 points on a line and n >= 1 free points give a
matroid with the half-plane property if and only if (m-4)(n-5) <= 12 (Sokal; Gao and Wagner; see below). The paper also gives a positroid of rank three with 13 elements
that does not have the property.

## What was known

- **Sokal** announced in a survey of 2005 ([arXiv:math/0503607](https://arxiv.org/abs/math/0503607), footnote 22) a class
  of transversal matroids of rank three without the half-plane property. This refutes Conjecture 13.16 of
  [Choe, Oxley, Sokal and Wagner](https://arxiv.org/abs/math/0202034). The survey gives no example, and the paper that it announces did not appear. Sokal's
  unpublished manuscript of 2005, "More on the half-plane property for matroids", proves the criterion (m-4)(n-5) <= 12 for m points on a line and n free points
  by the same method as our paper; it is cited with the author's permission.
- **Gao and Wagner** ([arXiv:1411.7735](https://arxiv.org/abs/1411.7735), Theorem 3), in a draft of 2014, gave the first public proof of this criterion that we know of, as the case of rank
  three of a theorem for every rank. So the criterion, and the failure of the half-plane property in the example with 17 elements, are not new; we learned of both
  sources after our proof was written. That these matroids are positroids also follows from a remark in Tewari's paper. What we add in rank three is the link to
  the questions above, the explicit matrices, the example with 13 elements, and the Lean proof for 17 elements.
- **Alexandersson and Jal** ([arXiv:2410.00127](https://arxiv.org/abs/2410.00127), Theorem 4.3) gave a lattice path matroid of rank six without the
  half-plane property. Lattice path matroids are positroids, so this settled the question for positroids of arbitrary rank.
  A [page on Alexandersson's web site](https://www.symmetricfunctions.com/positroidRayleighProof.htm) (in its public repository since 2026-12-22) describes a positroid of rank six that is not even Rayleigh.
- **Choe and Wagner** ([arXiv:math/0307096](https://arxiv.org/abs/math/0307096), Proposition 5.9) gave a transversal matroid of rank four that is not Rayleigh. The presentation
  given there is not that of a bicircular matroid. The same holds for the further examples of
  Huh, Schröter and Wang ([arXiv:1806.02675](https://arxiv.org/abs/1806.02675)), who also correct the numbers in that proof.
- **Semple and Welsh** (Combin. Probab. Comput. 17 (2008) 423-435, [doi:10.1017/S0963548307008978](https://doi.org/10.1017/S0963548307008978)) study the same
  inequality for random independent sets and random spanning sets of a matroid. Bicircular matroids do not occur there. By their Proposition 4.3, a
  matroid that is not Rayleigh also violates the inequality for independent sets and for spanning sets, at suitable positive weights.

The matroid with 17 elements is a lattice path matroid. It therefore contradicts Theorem 1 (proved as Theorem 16) of the paper that asks
the questions, which says that lattice path matroids have the half-plane property; so does the theorem of Alexandersson and Jal. Tewari informed us
that Alexandersson and Jal had already pointed out that the theorem fails, that the problem with principal extensions was already known, and that a corrected
arXiv version is planned. Section 4 of our paper names the step of the proof that fails: one weight vector has to satisfy an equation for every basis, and the vector chosen there does not satisfy
all of them.

## Status (2026-12-28)

| | |
|---|---|
| Original questions | Problem 32: answered, no to both parts. Problem 35: answered, no; for all positroids this was known, in rank three the criterion (m-4)(n-5) <= 12, and so the failure for the matroid with 17 elements, was known (Sokal; Gao and Wagner), but we found no source that connects it with the question; the example with 13 elements is ours |
| Not proved | The smallest examples; which positroids of rank three have the property; anything about pairs of elements of a bicircular matroid that share a vertex |
| Proof | Written, complete, can be followed by hand: [note.pdf](note.pdf). Archived at [doi:10.5281/zenodo.25724334](https://doi.org/10.5281/zenodo.25724334) |
| Computer part | Not needed for the proofs. The programs in [checks](checks/) recompute every number and formula in exact arithmetic, in a few seconds |
| Lean | The two main examples, with 14 and 17 elements, in [lean](lean/), with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Not in Lean: the formula for m parallel edges, the examples with 13 elements, the simple graph, the criterion (m-4)(n-5) <= 12, the implication from the half-plane property to the Rayleigh property, and the discussion of lattice path matroids |
| Review | No human expert has refereed the proofs or the paper. A separate AI agent (Claude) checked the arguments from working notes with programs of its own and found the examples correct; the paper arranges the proofs differently. Another one compared the statements in Lean with the questions. A third one, which had not taken part in the writing, read the paper, went through every proof, recomputed the numbers with a program of its own, compared the citations with the sources and corrected details of the wording. A fourth one did the same again after the credit to Sokal had been added. The credit to Gao and Wagner was added after that; a fifth one checked the passages changed since then against the sources |
| Earlier sources | See above. For bicircular matroids we did not find an earlier answer; for positroids of rank three we found none that is stated as such, but the answer follows from the papers of Gao and Wagner and of Tewari (search of 2026-12-28) |

## Check it yourself

The programs were tested with Python 3.12 and need one package:

```bash
cd checks && python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
```

```bash
.venv/bin/python run_all.py
```

The last line should be `ALL CHECKS PASSED`; the run takes a few seconds.

| Program | What it does |
|---|---|
| `bicircular.py` | compares the formulas for the four weights with an enumeration of all bases for 81 graphs with random weights, checks the identities, counts the bases of every example without the formulas, and evaluates two exact zeros |
| `positroid.py` | computes all minors, the bases and the polynomials of the positroids with 17 and 13 elements, exact zeros with all imaginary parts positive, and the discriminant for m points on a line and n free points |
| `extension.py` | checks the equations for nice principal extensions in Section 4 and the polynomial of the matroid of Alexandersson and Jal |

The programs contain controls, changed statements that have to fail. The Lean proof does not use the programs; how to build it is described in
[lean/README.md](lean/README.md).

## Corrections

If you find an error or an earlier source, please open an issue. Corrections are recorded on this page.

## Credit and use of AI

The questions are Tewari's. The criterion for points on a line and free points was first proved by Sokal, in the unpublished manuscript described above, and first made public by Gao and Wagner; we thank
Alan Sokal for sending it and for the permission to cite it. The matroids of points on lines and the notion of a nice extension come from the paper of Choe, Oxley, Sokal and Wagner,
and that the half-plane property implies the Rayleigh property is a result of Choe and Wagner.

The examples, the proofs, the programs, the Lean files and the text were produced with Anthropic's Claude Opus 5.6, directed by the
author, Ignacio Bolívar Centeno. They were checked by separate AI agents and, for the two main examples, by Lean.

## Licence

Text and data: [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Programs and Lean code: [Apache 2.0](LICENSE-APACHE-2.0.txt).
