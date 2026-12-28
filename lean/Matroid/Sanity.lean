import Matroid.ExampleB
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Tactic.FinCases

/-!
# Sanity checks: the definitions on small cases with known answers

The independent sets are decided with the search of `Matroid/Count.lean`, which is proved equal to the definition by
cycles and components.
-/

open Finset MvPolynomial

/-! ### Independence in small multigraphs -/

namespace Multigraph

/-- Decide `BicircularIndep` for the graph with the ends `a`, `b`. -/
theorem indep_iff_search {n m : ℕ} (a b : Fin m → Fin n) (l : List (Fin m)) (hl : l.Nodup) :
    (⟨fun e => s(a e, b e)⟩ : Multigraph (Fin n) (Fin m)).BicircularIndep {e | e ∈ l} ↔ search a b l [] = true := by
  rw [bicircularIndep_iff, hasChoice_iff_search _ a b (fun _ => rfl) l hl]

/-- Three parallel edges: any two are independent (one cycle), all three are not. -/
example : (⟨fun e => s(![0, 0, 0] e, ![1, 1, 1] e)⟩ : Multigraph (Fin 2) (Fin 3)).BicircularIndep {e | e ∈ [0, 2]} :=
  (indep_iff_search ![0, 0, 0] ![1, 1, 1] _ (by decide)).2 (by decide)

example : ¬ (⟨fun e => s(![0, 0, 0] e, ![1, 1, 1] e)⟩ : Multigraph (Fin 2) (Fin 3)).BicircularIndep
    {e | e ∈ [0, 1, 2]} := fun h =>
  absurd ((indep_iff_search ![0, 0, 0] ![1, 1, 1] _ (by decide)).1 h) (by decide)

/-- Two loops at different vertices: independent when nothing joins them, dependent when an edge joins them. -/
example : (⟨fun e => s(![0, 1, 0] e, ![0, 1, 1] e)⟩ : Multigraph (Fin 2) (Fin 3)).BicircularIndep {e | e ∈ [0, 1]} :=
  (indep_iff_search ![0, 1, 0] ![0, 1, 1] _ (by decide)).2 (by decide)

example : ¬ (⟨fun e => s(![0, 1, 0] e, ![0, 1, 1] e)⟩ : Multigraph (Fin 2) (Fin 3)).BicircularIndep
    {e | e ∈ [0, 1, 2]} := fun h =>
  absurd ((indep_iff_search ![0, 1, 0] ![0, 1, 1] _ (by decide)).1 h) (by decide)

/-- A triangle is independent; the complete graph on four vertices without one edge is not. -/
example : (⟨fun e => s(![0, 1, 2, 0, 1] e, ![1, 2, 0, 3, 3] e)⟩ : Multigraph (Fin 4) (Fin 5)).BicircularIndep
    {e | e ∈ [0, 1, 2]} :=
  (indep_iff_search ![0, 1, 2, 0, 1] ![1, 2, 0, 3, 3] _ (by decide)).2 (by decide)

example : ¬ (⟨fun e => s(![0, 1, 2, 0, 1] e, ![1, 2, 0, 3, 3] e)⟩ : Multigraph (Fin 4) (Fin 5)).BicircularIndep
    {e | e ∈ [0, 1, 2, 3, 4]} := fun h =>
  absurd ((indep_iff_search ![0, 1, 2, 0, 1] ![1, 2, 0, 3, 3] _ (by decide)).1 h) (by decide)

end Multigraph

/-! ### The matroid with two elements and the single basis `{0, 1}` has all the properties -/

namespace Matroid

theorem basisPoly_free (R : Type*) [CommSemiring R] :
    (freeOn (Set.univ : Set (Fin 2))).basisPoly R = X 0 * X 1 := by
  classical
  have : (univ.filter fun B : Finset (Fin 2) => (freeOn (Set.univ : Set (Fin 2))).IsBase (B : Set (Fin 2))) =
      {univ} := by
    ext B; simp [freeOn_isBase_iff]
  unfold basisPoly
  convert (Finset.sum_singleton (fun B : Finset (Fin 2) => ∏ i ∈ B, (X i : MvPolynomial (Fin 2) R)) univ)
  simp [Fin.prod_univ_two]

example : (freeOn (Set.univ : Set (Fin 2))).HasHalfPlaneProperty := by
  intro z hz
  have h : ∀ i, z i ≠ 0 := fun i h => by have := hz i; simp [h] at this
  simp [basisPoly_free, h 0, h 1]

example : (freeOn (Set.univ : Set (Fin 2))).IsStronglyRayleigh := by
  intro x i j
  fin_cases i <;> fin_cases j <;> simp [basisPoly_free, mul_comm]
  all_goals exact mul_self_nonneg _

/-- It is a positroid: the columns of the identity matrix. -/
example : (freeOn (Set.univ : Set (Fin 2))).IsPositroidOfRank 2 := by
  have hs : ∀ s : Fin 2 ↪o Fin 2, (s : Fin 2 → Fin 2) = id := fun s => by
    have : s 0 < s 1 := s.strictMono (by decide)
    ext i; fin_cases i <;> simp <;> omega
  refine ⟨1, fun s => by simp [hs s], rfl, fun B => ?_⟩
  rw [freeOn_isBase_iff]
  constructor
  · rintro rfl; exact ⟨RelEmbedding.refl _, by simp, by simp⟩
  · rintro ⟨s, rfl, -⟩; simp [hs s]

end Matroid
