# Lean proof of the two main examples

Lean 4 and Mathlib, version 4.36.0 of both. [`Matroid/Main.lean`](Matroid/Main.lean) proves that these four statements, from
[`Matroid/Statement.lean`](Matroid/Statement.lean), are false:

```lean
def AllBicircularRayleigh : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), M.IsBicircular → M.IsRayleigh

def AllBicircularHalfPlane : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), M.IsBicircular → M.HasHalfPlaneProperty

def AllRankThreePositroidsHalfPlane : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), M.IsPositroidOfRank 3 → M.HasHalfPlaneProperty

def AllRankThreePositroidsStronglyRayleigh : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), M.IsPositroidOfRank 3 → M.IsStronglyRayleigh
```

The negations are the theorems `Matroid.not_allBicircularRayleigh`, `not_allBicircularHalfPlane`, `not_allRankThreePositroidsHalfPlane` and
`not_allRankThreePositroidsStronglyRayleigh`. The examples are stated explicitly:

```lean
theorem bicircular_counterexample :
    ∃ (G : Multigraph (Fin 5) (Fin 14)) (M : Matroid (Fin 14)),
      G.ends = ![s(0, 1), s(0, 1), s(0, 1), s(1, 2), s(1, 2), s(1, 2), s(2, 3), s(2, 3), s(2, 3),
        s(3, 4), s(3, 4), s(3, 4), s(2, 2), s(0, 4)] ∧
      M.IsBicircularOf G ∧ (∀ B : Set (Fin 14), M.IsBase B ↔ G.SpanningUnicyclic B) ∧
      ¬ M.IsRayleigh ∧ ¬ M.HasHalfPlaneProperty

theorem positroid_counterexample :
    ∃ (A : Matrix (Fin 3) (Fin 17) ℝ) (M : Matroid (Fin 17)),
      (∀ i, A 0 i = 1 ∧ A 1 i = (i.val : ℝ) + 1 ∧ A 2 i = max 0 ((i.val : ℝ) + 1 - 8) ^ 2) ∧
      (∀ s : Fin 3 ↪o Fin 17, 0 ≤ (A.submatrix id s).det) ∧ M.IsColumnMatroidOf A ∧
      ¬ M.HasHalfPlaneProperty ∧ ¬ M.IsStronglyRayleigh
```

`Matroid.bicircular_counts` gives the four numbers 432, 144, 423, 144. In terms of [the paper](../note.pdf) this is Theorem 1.1(a) for m = 3 and
Theorem 1.2(a) without the words "lattice path matroid". The rest of the paper is not in Lean: the formulas for general m, the examples with 13
elements, the simple graph, the criterion (m-4)(n-5) <= 12, the implication from the half-plane property to the Rayleigh property (both are disproved
directly) and Section 4.

## The definitions to read

What has to be read by a person is the statement above and the definitions in [`Matroid/Defs.lean`](Matroid/Defs.lean), about ninety lines with
their comments. `Matroid`, `IsBase` and `Indep` are Mathlib's.

```lean
structure Multigraph (V E : Type*) where
  ends : E → Sym2 V                                  -- s(v, v) is a loop at v

def verts (C : Set E) : Set V := {u | ∃ e ∈ C, u ∈ G.ends e}

def skeleton (I : Set E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ I, G.ends e = s(u, v)     -- two proofs omitted here

def Joined (I : Set E) (u w : V) : Prop := (G.skeleton I).Reachable u w

def IsCycle (C : Set E) : Prop :=
  ∃ (n : ℕ) (v : Fin (n + 1) → V) (e : Fin (n + 1) → E), Function.Injective v ∧ Function.Injective e ∧
    (∀ i, G.ends (e i) = s(v i, v (i + 1))) ∧ C = Set.range e

def BicircularIndep (I : Set E) : Prop :=
  ∀ C C' : Set E, C ⊆ I → C' ⊆ I → G.IsCycle C → G.IsCycle C' →
    (∃ u ∈ G.verts C, ∃ w ∈ G.verts C', G.Joined I u w) → C = C'

def SpanningUnicyclic (B : Set E) : Prop :=
  ∀ w : V, ∃! C : Set E, C ⊆ B ∧ G.IsCycle C ∧ ∃ u ∈ G.verts C, G.Joined B w u

structure IsBicircularOf {V : Type*} (M : Matroid E) (G : Multigraph V E) : Prop where
  ground : M.E = Set.univ
  indep_iff : ∀ I : Set E, M.Indep I ↔ G.BicircularIndep I

def IsBicircular (M : Matroid E) : Prop :=
  ∃ (V : Type) (_ : Finite V) (G : Multigraph V E), M.IsBicircularOf G

structure IsColumnMatroidOf {k n : ℕ} (M : Matroid (Fin n)) (A : Matrix (Fin k) (Fin n) ℝ) : Prop where
  ground : M.E = Set.univ
  isBase_iff : ∀ B : Set (Fin n), M.IsBase B ↔ ∃ s : Fin k ↪o Fin n, B = Set.range s ∧ (A.submatrix id s).det ≠ 0

def IsPositroidOfRank {n : ℕ} (M : Matroid (Fin n)) (k : ℕ) : Prop :=
  ∃ A : Matrix (Fin k) (Fin n) ℝ, (∀ s : Fin k ↪o Fin n, 0 ≤ (A.submatrix id s).det) ∧ M.IsColumnMatroidOf A

noncomputable def basisPoly (R : Type*) [CommSemiring R] (M : Matroid E) : MvPolynomial E R :=
  ∑ B ∈ univ.filter (fun B : Finset E => M.IsBase (B : Set E)), ∏ i ∈ B, X i

def IsRayleigh (M : Matroid E) : Prop :=
  ∀ x : E → ℝ, (∀ i, 0 < x i) → ∀ i j : E,
    eval x (pderiv i (pderiv j (M.basisPoly ℝ))) * eval x (M.basisPoly ℝ) ≤
      eval x (pderiv i (M.basisPoly ℝ)) * eval x (pderiv j (M.basisPoly ℝ))

def HasHalfPlaneProperty (M : Matroid E) : Prop :=
  ∀ z : E → ℂ, (∀ i, 0 < (z i).im) → eval z (M.basisPoly ℂ) ≠ 0
```

`IsStronglyRayleigh` is `IsRayleigh` without the condition that all `x i` are positive.

- A graph may have loops and parallel edges. Two cycles are compared as edge sets, and a set of edges is independent if two cycles in the same
  component are always equal. `n = 0` in `IsCycle` is a loop and `n = 1` a pair of parallel edges.
- `s : Fin k ↪o Fin n` is an increasing map, that is, a choice of `k` columns in their order.
- `Defs.lean` and `Sanity.lean` also test the definitions on small cases with known answers.

## Build

The folder contains all files that are needed except Mathlib. With [elan](https://github.com/leanprover/elan) installed, in this folder:

```bash
lake exe cache get
```

```bash
lake build
```

The first command downloads the compiled Mathlib library. The second compiles the 12 files of this folder, which takes less than a minute and
about 1 GB of memory; `Matroid/Main.lean` prints the axioms, which are `propext`, `Classical.choice` and `Quot.sound`. `native_decide` is not used. Lake prints
warnings that Mathlib files are imported without the module system; they have no effect on the proofs.

`lake build` was run in a copy of this folder, offline, with Mathlib v4.36.0 already installed. `lake exe cache get` was not run in this folder.

## Contents

| File | Content |
|---|---|
| `Defs` | the definitions, with small examples |
| `Statement` | the four statements that are refuted |
| `Main` | the theorems, the four numbers, the axioms |
| `Choice` | at most one cycle in each component if and only if the edges can choose different ends (`Multigraph.bicircularIndep_iff`) |
| `Bicircular` | the independent sets of a bicircular matroid satisfy the axioms of a matroid; its bases |
| `Column` | the matroid of the columns of a real matrix |
| `Poly` | values of the basis generating polynomial and of its derivatives; `Im z > 0` and `Re z > 0` give the same property |
| `Count` | counting sets in the kernel of Lean, with a proof that the count is correct |
| `ExampleA` | the bicircular matroid with 14 elements: the numbers, the failure of the Rayleigh property, an explicit zero |
| `ExampleB`, `ExampleBPoly` | the positroid with 17 elements: minors, bases, polynomial, an explicit zero, the failure of the strong Rayleigh property |
| `Sanity` | tests of the definitions |

The files were written by agents running Anthropic's Claude Opus 5.6.
