import Matroid.Count
import Matroid.Poly
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The bicircular matroid with 14 elements that is not Rayleigh

Vertices `0, 1, 2, 3, 4`; three parallel edges between `i` and `i+1` for `i = 0, 1, 2, 3` (edges `0, ..., 11`); a loop
at the vertex `2` (edge `12`); one edge between `0` and `4` (edge `13`). With all weights one the numbers of bases with
neither, only the loop, only the edge `13`, both are `432, 144, 423, 144`, and `144 * 423 < 432 * 144`.
-/

open Finset MvPolynomial

namespace ExampleA

/-- first end of each edge -/
def a : Fin 14 → Fin 5 := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 2, 0]

/-- second end of each edge -/
def b : Fin 14 → Fin 5 := ![1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 2, 4]

/-- the graph -/
def G : Multigraph (Fin 5) (Fin 14) := ⟨fun e => s(a e, b e)⟩

/-- its bicircular matroid -/
def M : Matroid (Fin 14) := G.bicircularMatroid

theorem isBicircularOf : M.IsBicircularOf G := G.bicircularMatroid_isBicircularOf

/-- The edges `0, 3, 6, 9, 12` (one edge of each class and the loop) form a basis. -/
theorem isBase_iff (B : Finset (Fin 14)) : M.IsBase (B : Set (Fin 14)) ↔ G.HasChoice (B : Set (Fin 14)) ∧ #B = 5 := by
  have h0 : G.HasChoice ((({0, 3, 6, 9, 12} : Finset (Fin 14)) : Set (Fin 14))) := by
    have h1 : ((({0, 3, 6, 9, 12} : Finset (Fin 14)) : Set (Fin 14))) =
        {e | e ∈ ([0, 3, 6, 9, 12] : List (Fin 14))} := by ext e; simp
    rw [h1, G.hasChoice_iff_search a b (fun _ => rfl) [0, 3, 6, 9, 12] (by decide)]
    decide
  rw [isBicircularOf.isBase_iff_card h0 (by rw [Set.ncard_coe_finset]; simp), Set.ncard_coe_finset]
  simp

/-- The bases are the spanning edge sets in which every component has exactly one cycle. -/
theorem isBase_iff_spanningUnicyclic (B : Set (Fin 14)) : M.IsBase B ↔ G.SpanningUnicyclic B := by
  classical
  rw [Multigraph.spanningUnicyclic_iff, ← Set.coe_toFinset B, isBase_iff, Set.ncard_coe_finset]
  simp

/-- The bases with `Q` are counted by running through the 2002 lists of five edges. -/
theorem card_bases (Q : Finset (Fin 14) → Prop) (q : List (Fin 14) → Bool)
    (h : ∀ (l : List (Fin 14)) (B : Finset (Fin 14)), l.Nodup → B.1 = ↑l → (Q B ↔ q l = true))
    [DecidablePred fun B : Finset (Fin 14) => M.IsBase (B : Set (Fin 14)) ∧ Q B] :
    #(univ.filter fun B : Finset (Fin 14) => M.IsBase (B : Set (Fin 14)) ∧ Q B) =
      (List.sublistsLen 5 (List.finRange 14)).countP fun l => q l && search a b l [] := by
  classical
  rw [← card_filter_powersetCard (fun B => Q B ∧ G.HasChoice (B : Set (Fin 14)))]
  · congr 1
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ, isBase_iff]
    tauto
  · intro l B hl hB
    have : (B : Set (Fin 14)) = {e | e ∈ l} := by
      ext e
      simp only [mem_coe, Set.mem_ofPred_eq]
      rw [← Finset.mem_val, hB, Multiset.mem_coe]
    rw [this, G.hasChoice_iff_search a b (fun _ => rfl) l hl, h l B hl hB, Bool.and_eq_true]

theorem mem_iff_of_val {n : ℕ} {l : List (Fin n)} {B : Finset (Fin n)} (hB : B.1 = ↑l) (e : Fin n) : e ∈ B ↔ e ∈ l := by
  rw [← Finset.mem_val, hB, Multiset.mem_coe]

/-- whether the loop `12` and the edge `13` belong to `B` -/
def kind (B : Finset (Fin 14)) : Bool × Bool := (decide (12 ∈ B), decide (13 ∈ B))

open Classical in
/-- The four numbers of bases: neither, only the loop, only the edge `13`, both. -/
theorem counts :
    #(univ.filter fun B : Finset (Fin 14) => M.IsBase (B : Set (Fin 14)) ∧ kind B = (false, false)) = 432 ∧
    #(univ.filter fun B : Finset (Fin 14) => M.IsBase (B : Set (Fin 14)) ∧ kind B = (true, false)) = 144 ∧
    #(univ.filter fun B : Finset (Fin 14) => M.IsBase (B : Set (Fin 14)) ∧ kind B = (false, true)) = 423 ∧
    #(univ.filter fun B : Finset (Fin 14) => M.IsBase (B : Set (Fin 14)) ∧ kind B = (true, true)) = 144 := by
  have key : ∀ k : Bool × Bool,
      #(univ.filter fun B : Finset (Fin 14) => M.IsBase (B : Set (Fin 14)) ∧ kind B = k) =
      (List.sublistsLen 5 (List.finRange 14)).countP fun l =>
        decide ((decide (12 ∈ l), decide (13 ∈ l)) = k) && search a b l [] := fun k =>
    card_bases _ _ fun l B _ hB => by simp only [kind, mem_iff_of_val hB, decide_eq_true_eq]
  simp only [key]
  decide +kernel

theorem not_isRayleigh : ¬ M.IsRayleigh := by
  classical
  intro h
  have h1 := h (fun _ => 1) (fun _ => one_pos) 12 13
  rw [M.eval_pderiv_pderiv_basisPoly _ (by decide), M.eval_basisPoly, M.eval_pderiv_basisPoly,
    M.eval_pderiv_basisPoly] at h1
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  -- all bases, bases with the loop, bases with the edge `13`, bases with both
  have c0 : #(univ.filter fun B : Finset (Fin 14) => M.IsBase (B : Set (Fin 14))) = 1143 := by
    have := card_bases (fun _ => True) (fun _ => true) (fun _ _ _ _ => by simp)
    simp only [and_true] at this
    rw [this]; decide +kernel
  have c1 : #(univ.filter fun B : Finset (Fin 14) => M.IsBase (B : Set (Fin 14)) ∧ 12 ∈ B) = 288 := by
    rw [card_bases (fun B => 12 ∈ B) (fun l => decide (12 ∈ l)) (fun l B _ hB => by simp [mem_iff_of_val hB])]
    decide +kernel
  have c2 : #(univ.filter fun B : Finset (Fin 14) => M.IsBase (B : Set (Fin 14)) ∧ 13 ∈ B) = 567 := by
    rw [card_bases (fun B => 13 ∈ B) (fun l => decide (13 ∈ l)) (fun l B _ hB => by simp [mem_iff_of_val hB])]
    decide +kernel
  have c3 : #(univ.filter fun B : Finset (Fin 14) => M.IsBase (B : Set (Fin 14)) ∧ 12 ∈ B ∧ 13 ∈ B) = 144 := by
    rw [card_bases (fun B => 12 ∈ B ∧ 13 ∈ B) (fun l => decide (12 ∈ l) && decide (13 ∈ l))
      (fun l B _ hB => by simp [mem_iff_of_val hB])]
    decide +kernel
  rw [c0, c1, c2, c3] at h1
  norm_num at h1

/-- The value of the basis generating polynomial when the twelve parallel edges have the same value `y`. -/
theorem eval_eq {y x w : ℂ} (hy : y ≠ 0) :
    eval (fun i : Fin 14 => if i = 12 then x else if i = 13 then w else y) (M.basisPoly ℂ) =
      432 * y ^ 5 + 144 * y ^ 4 * x + 423 * y ^ 4 * w + 144 * y ^ 3 * x * w := by
  classical
  obtain ⟨c00, c10, c01, c11⟩ := counts
  let f : Bool × Bool → ℂ := fun k => y ^ 5 * (if k.1 then x / y else 1) * (if k.2 then w / y else 1)
  have hz : ∀ i : Fin 14, (if i = 12 then x else if i = 13 then w else y) =
      y * (if i = 12 then x / y else 1) * (if i = 13 then w / y else 1) := fun i => by
    by_cases h1 : i = 12
    · subst h1; simp; field_simp
    · by_cases h2 : i = 13
      · subst h2; simp; field_simp
      · simp [h1, h2]
  have hprod : ∀ B ∈ univ.filter (fun B : Finset (Fin 14) => M.IsBase (B : Set (Fin 14))),
      ∏ i ∈ B, (if i = 12 then x else if i = 13 then w else y) = f (kind B) := fun B hB => by
    have hc : #B = 5 := ((isBase_iff B).1 (mem_filter.1 hB).2).2
    simp only [hz, Finset.prod_mul_distrib, Finset.prod_const, hc, Finset.prod_ite_eq', f, kind, decide_eq_true_eq]
  rw [M.eval_basisPoly, Finset.sum_congr rfl hprod, ← Finset.sum_fiberwise' _ kind f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_const, Finset.filter_filter, c00, c10, c01, c11, f, nsmul_eq_mul]
  simp
  field_simp
  ring

/-- The basis generating polynomial vanishes at a point with all imaginary parts positive: the parallel edges have
the value `1 + i/20`, the edge `13` has `-1 + i/20` and the loop has `-3 + 61 i/128`. -/
theorem not_hasHalfPlaneProperty : ¬ M.HasHalfPlaneProperty := by
  intro h
  have hy : (⟨1, 1 / 20⟩ : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  refine h (fun i => if i = 12 then ⟨-3, 61 / 128⟩ else if i = 13 then ⟨-1, 1 / 20⟩ else ⟨1, 1 / 20⟩) ?_ ?_
  · intro i; split_ifs <;> norm_num
  · rw [eval_eq hy]
    have : (48 * ⟨1, 1 / 20⟩ ^ 2 + 16 * ⟨1, 1 / 20⟩ * ⟨-3, 61 / 128⟩ + 47 * ⟨1, 1 / 20⟩ * ⟨-1, 1 / 20⟩ +
        16 * ⟨-3, 61 / 128⟩ * ⟨-1, 1 / 20⟩ : ℂ) = 0 := by
      apply Complex.ext <;> simp [pow_two] <;> norm_num
    linear_combination 9 * (⟨1, 1 / 20⟩ : ℂ) ^ 3 * this

end ExampleA
