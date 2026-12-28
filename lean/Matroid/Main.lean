import Matroid.Statement
import Matroid.ExampleA
import Matroid.ExampleBPoly

/-!
# Main theorems

(A) A bicircular matroid with 14 elements that is not Rayleigh and does not have the half-plane property.
(B) A positroid of rank three with 17 elements that does not have the half-plane property and is not strongly Rayleigh.
-/

open Finset

namespace Matroid

/-! ### (A) Bicircular matroids -/

/-- The graph: vertices `0, ..., 4`, three parallel edges between `i` and `i + 1`, a loop at `2` (edge `12`) and one
edge between `0` and `4` (edge `13`). The bases of its bicircular matroid are the spanning edge sets in which every
component has exactly one cycle; the matroid is neither Rayleigh nor half-plane. -/
theorem bicircular_counterexample :
    ∃ (G : Multigraph (Fin 5) (Fin 14)) (M : Matroid (Fin 14)),
      G.ends = ![s(0, 1), s(0, 1), s(0, 1), s(1, 2), s(1, 2), s(1, 2), s(2, 3), s(2, 3), s(2, 3),
        s(3, 4), s(3, 4), s(3, 4), s(2, 2), s(0, 4)] ∧
      M.IsBicircularOf G ∧ (∀ B : Set (Fin 14), M.IsBase B ↔ G.SpanningUnicyclic B) ∧
      ¬ M.IsRayleigh ∧ ¬ M.HasHalfPlaneProperty :=
  ⟨ExampleA.G, ExampleA.M, by ext i; fin_cases i <;> rfl, ExampleA.isBicircularOf,
    ExampleA.isBase_iff_spanningUnicyclic, ExampleA.not_isRayleigh, ExampleA.not_hasHalfPlaneProperty⟩

open Classical in
/-- The numbers of spanning unicyclic edge sets of this graph with neither `12` nor `13`, only `12`, only `13`, both. -/
theorem bicircular_counts :
    #{B : Finset (Fin 14) | ExampleA.G.SpanningUnicyclic (B : Set (Fin 14)) ∧ 12 ∉ B ∧ 13 ∉ B} = 432 ∧
    #{B : Finset (Fin 14) | ExampleA.G.SpanningUnicyclic (B : Set (Fin 14)) ∧ 12 ∈ B ∧ 13 ∉ B} = 144 ∧
    #{B : Finset (Fin 14) | ExampleA.G.SpanningUnicyclic (B : Set (Fin 14)) ∧ 12 ∉ B ∧ 13 ∈ B} = 423 ∧
    #{B : Finset (Fin 14) | ExampleA.G.SpanningUnicyclic (B : Set (Fin 14)) ∧ 12 ∈ B ∧ 13 ∈ B} = 144 := by
  have h := ExampleA.counts
  simpa only [ExampleA.isBase_iff_spanningUnicyclic, ExampleA.kind, Prod.mk.injEq, decide_eq_true_eq,
    decide_eq_false_iff_not] using h

theorem exists_bicircular_not_isRayleigh : ∃ M : Matroid (Fin 14), M.IsBicircular ∧ ¬ M.IsRayleigh :=
  ⟨ExampleA.M, ⟨Fin 5, inferInstance, ExampleA.G, ExampleA.isBicircularOf⟩, ExampleA.not_isRayleigh⟩

theorem exists_bicircular_not_hasHalfPlaneProperty :
    ∃ M : Matroid (Fin 14), M.IsBicircular ∧ ¬ M.HasHalfPlaneProperty :=
  ⟨ExampleA.M, ⟨Fin 5, inferInstance, ExampleA.G, ExampleA.isBicircularOf⟩, ExampleA.not_hasHalfPlaneProperty⟩

theorem not_allBicircularRayleigh : ¬ AllBicircularRayleigh := fun h =>
  let ⟨M, h1, h2⟩ := exists_bicircular_not_isRayleigh; h2 (h 14 M h1)

theorem not_allBicircularHalfPlane : ¬ AllBicircularHalfPlane := fun h =>
  let ⟨M, h1, h2⟩ := exists_bicircular_not_hasHalfPlaneProperty; h2 (h 14 M h1)

/-! ### (B) Positroids of rank three -/

/-- The `3 × 17` matrix with the columns `(1, t, max(0, t-8)^2)`, `t = 1, ..., 17`, has nonnegative maximal minors, and
the matroid of its columns has neither the half-plane property nor the strong Rayleigh property. -/
theorem positroid_counterexample :
    ∃ (A : Matrix (Fin 3) (Fin 17) ℝ) (M : Matroid (Fin 17)),
      (∀ i, A 0 i = 1 ∧ A 1 i = (i.val : ℝ) + 1 ∧ A 2 i = max 0 ((i.val : ℝ) + 1 - 8) ^ 2) ∧
      (∀ s : Fin 3 ↪o Fin 17, 0 ≤ (A.submatrix id s).det) ∧ M.IsColumnMatroidOf A ∧
      ¬ M.HasHalfPlaneProperty ∧ ¬ M.IsStronglyRayleigh :=
  ⟨ExampleB.A, ExampleB.M, fun _ => ⟨rfl, rfl, rfl⟩, fun s => (ExampleB.det_A s).1, ExampleB.isColumnMatroidOf,
    ExampleB.not_hasHalfPlaneProperty, ExampleB.not_isStronglyRayleigh⟩

theorem exists_positroid_not_hasHalfPlaneProperty :
    ∃ M : Matroid (Fin 17), M.IsPositroidOfRank 3 ∧ ¬ M.HasHalfPlaneProperty :=
  ⟨ExampleB.M, ExampleB.isPositroidOfRank, ExampleB.not_hasHalfPlaneProperty⟩

theorem exists_positroid_not_isStronglyRayleigh :
    ∃ M : Matroid (Fin 17), M.IsPositroidOfRank 3 ∧ ¬ M.IsStronglyRayleigh :=
  ⟨ExampleB.M, ExampleB.isPositroidOfRank, ExampleB.not_isStronglyRayleigh⟩

theorem not_allRankThreePositroidsHalfPlane : ¬ AllRankThreePositroidsHalfPlane := fun h =>
  let ⟨M, h1, h2⟩ := exists_positroid_not_hasHalfPlaneProperty; h2 (h 17 M h1)

theorem not_allRankThreePositroidsStronglyRayleigh : ¬ AllRankThreePositroidsStronglyRayleigh := fun h =>
  let ⟨M, h1, h2⟩ := exists_positroid_not_isStronglyRayleigh; h2 (h 17 M h1)

end Matroid

#print axioms Matroid.bicircular_counterexample
#print axioms Matroid.bicircular_counts
#print axioms Matroid.not_allBicircularRayleigh
#print axioms Matroid.not_allBicircularHalfPlane
#print axioms Matroid.positroid_counterexample
#print axioms Matroid.not_allRankThreePositroidsHalfPlane
#print axioms Matroid.not_allRankThreePositroidsStronglyRayleigh
#print axioms Matroid.IsBicircularOf.isBase_iff
#print axioms Matroid.hasHalfPlaneProperty_iff_re
