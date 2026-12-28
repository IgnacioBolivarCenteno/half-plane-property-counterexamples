import Matroid.Column
import Matroid.Poly
import Matroid.Count
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# A positroid of rank three with 17 elements, without the half-plane property and not strongly Rayleigh

The columns of the matrix are `(1, t, max(0, t-8)^2)` for `t = 1, ..., 17`; the column with index `i : Fin 17` has
`t = i + 1`. All minors are nonnegative and the minor of three columns is zero only when all three have `t ≤ 8`:
eight points on a line and nine free points.
-/

open Finset MvPolynomial

namespace ExampleB

/-- the parameter `t = i + 1` of the column `i` -/
def t (i : Fin 17) : ℝ := (i.val : ℝ) + 1

/-- the matrix with the columns `(1, t, max(0, t-8)^2)` -/
noncomputable def A : Matrix (Fin 3) (Fin 17) ℝ :=
  Matrix.of ![fun _ => 1, fun i => t i, fun i => max 0 (t i - 8) ^ 2]

/-- The minor of the columns `s 0 < s 1 < s 2` is nonnegative, and positive exactly when `s 2` has `t > 8`. -/
theorem det_A (s : Fin 3 ↪o Fin 17) :
    0 ≤ (A.submatrix id s).det ∧ ((A.submatrix id s).det ≠ 0 ↔ 8 ≤ (s 2).val) := by
  have h01 : (s 0).val < (s 1).val := s.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : (s 1).val < (s 2).val := s.strictMono (by decide : (1 : Fin 3) < 2)
  have hdet : (A.submatrix id s).det =
      (t (s 1) - t (s 0)) * (max 0 (t (s 2) - 8) ^ 2 - max 0 (t (s 1) - 8) ^ 2) -
        (t (s 2) - t (s 1)) * (max 0 (t (s 1) - 8) ^ 2 - max 0 (t (s 0) - 8) ^ 2) := by
    rw [Matrix.det_fin_three]
    simp [A]
    ring
  have e : ∀ i : Fin 17, (i.val < 8 ∧ max 0 (t i - 8) = 0) ∨ (8 ≤ i.val ∧ max 0 (t i - 8) = t i - 8 ∧ 9 ≤ t i) := by
    intro i
    by_cases hi : i.val < 8
    · have : ((i.val : ℕ) : ℝ) + 1 ≤ 8 := by exact_mod_cast hi
      exact Or.inl ⟨hi, max_eq_left (by unfold t; linarith)⟩
    · have : (8 : ℝ) ≤ (i.val : ℕ) := by exact_mod_cast not_lt.1 hi
      exact Or.inr ⟨not_lt.1 hi, max_eq_right (by unfold t; linarith), by unfold t; linarith⟩
  have ht01 : t (s 0) + 1 ≤ t (s 1) := by unfold t; exact_mod_cast Nat.succ_le_succ h01
  have ht12 : t (s 1) + 1 ≤ t (s 2) := by unfold t; exact_mod_cast Nat.succ_le_succ h12
  have low : ∀ i : Fin 17, i.val < 8 → t i ≤ 8 := fun i hi => by unfold t; exact_mod_cast hi
  suffices h : (8 ≤ (s 2).val → 0 < (A.submatrix id s).det) ∧ ((s 2).val < 8 → (A.submatrix id s).det = 0) by
    by_cases h2 : 8 ≤ (s 2).val
    · exact ⟨(h.1 h2).le, fun _ => h2, fun _ => (h.1 h2).ne'⟩
    · exact ⟨(h.2 (not_le.1 h2)).ge, fun h3 => absurd (h.2 (not_le.1 h2)) h3, fun h3 => absurd h3 h2⟩
  rw [hdet]
  generalize hp : t (s 0) = p at *
  generalize hq : t (s 1) = q at *
  generalize hr : t (s 2) = r at *
  constructor
  · intro h2
    obtain ⟨h, -⟩ | ⟨-, er, hr9⟩ := hr ▸ e (s 2)
    · omega
    rw [er]
    obtain ⟨h1, eq⟩ | ⟨h1, eq, hq9⟩ := hq ▸ e (s 1)
    · obtain ⟨-, ep⟩ | ⟨h, -⟩ := hp ▸ e (s 0)
      · rw [eq, ep]
        have : 0 < (q - p) * (r - 8) ^ 2 := mul_pos (by linarith) (pow_pos (by linarith) 2)
        linarith
      · omega
    · rw [eq]
      obtain ⟨h0, ep⟩ | ⟨-, ep, -⟩ := hp ▸ e (s 0)
      · rw [ep]
        have hp8 := hp ▸ low _ h0
        have h3 : 0 < (q - p) * (r - 8) := mul_pos (by linarith) (by linarith)
        have h4 : 0 ≤ (q - 8) * (8 - p) := mul_nonneg (by linarith) (by linarith)
        have : 0 < (r - q) * ((q - p) * (r - 8) + (q - 8) * (8 - p)) := mul_pos (by linarith) (by linarith)
        linarith
      · rw [ep]
        have : 0 < (q - p) * (r - q) * (r - p) :=
          mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
        linarith
  · intro h2
    obtain ⟨-, er⟩ | ⟨h, -⟩ := hr ▸ e (s 2)
    · obtain ⟨-, eq⟩ | ⟨h, -⟩ := hq ▸ e (s 1)
      · obtain ⟨-, ep⟩ | ⟨h, -⟩ := hp ▸ e (s 0)
        · rw [ep, eq, er]; ring
        · omega
      · omega
    · omega

/-- the increasing map with the values `0, 1, 16` -/
def s₀ : Fin 3 ↪o Fin 17 := OrderEmbedding.ofStrictMono ![0, 1, 16] (by decide)

/-- the matroid of the columns of `A` -/
noncomputable def M : Matroid (Fin 17) :=
  (Matroid.exists_isColumnMatroidOf A s₀ ((det_A s₀).2.2 (by decide))).choose

theorem isColumnMatroidOf : M.IsColumnMatroidOf A :=
  (Matroid.exists_isColumnMatroidOf A s₀ ((det_A s₀).2.2 (by decide))).choose_spec

theorem isPositroidOfRank : M.IsPositroidOfRank 3 := ⟨A, fun s => (det_A s).1, isColumnMatroidOf⟩

/-- The bases: all triples except those with all elements among the first eight. -/
theorem isBase_iff (B : Finset (Fin 17)) : M.IsBase (B : Set (Fin 17)) ↔ #B = 3 ∧ ∃ i ∈ B, 8 ≤ i.val := by
  classical
  rw [isColumnMatroidOf.isBase_iff]
  constructor
  · rintro ⟨s, hs, hdet⟩
    have hB : B = univ.image s := by
      apply Finset.coe_injective; rw [hs]; simp
    subst hB
    refine ⟨by rw [Finset.card_image_of_injective _ s.injective]; simp, s 2, by simp, (det_A s).2.1 hdet⟩
  · rintro ⟨h3, i, hi, hi8⟩
    refine ⟨B.orderEmbOfFin h3, (Finset.range_orderEmbOfFin B h3).symm, (det_A _).2.2 ?_⟩
    have : i ∈ Set.range (B.orderEmbOfFin h3) := by rw [Finset.range_orderEmbOfFin]; exact hi
    obtain ⟨j, rfl⟩ := this
    have : B.orderEmbOfFin h3 j ≤ B.orderEmbOfFin h3 2 := (B.orderEmbOfFin h3).monotone (Fin.le_last j)
    exact hi8.trans this

end ExampleB
