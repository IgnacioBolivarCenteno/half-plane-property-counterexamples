import Matroid.Defs

/-!
# Values of the basis generating polynomial and of its partial derivatives
-/

open Finset MvPolynomial

namespace Matroid

variable {E : Type*} {R : Type*} [CommSemiring R]

theorem pderiv_prod_X_of_notMem {B : Finset E} {i : E} (h : i ∉ B) :
    pderiv i (∏ j ∈ B, (X j : MvPolynomial E R)) = 0 := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    rw [Finset.mem_insert, not_or] at h
    rw [Finset.prod_insert ha, pderiv_mul, ih h.2, pderiv_X_of_ne (Ne.symm h.1)]
    simp

theorem pderiv_prod_X [DecidableEq E] (B : Finset E) (i : E) :
    pderiv i (∏ j ∈ B, (X j : MvPolynomial E R)) = if i ∈ B then ∏ j ∈ B.erase i, X j else 0 := by
  split_ifs with h
  · rw [← Finset.mul_prod_erase B _ h, pderiv_mul, pderiv_prod_X_of_notMem (Finset.notMem_erase i B)]
    simp
  · exact pderiv_prod_X_of_notMem h

variable [Fintype E]

open Classical in
theorem eval_basisPoly (M : Matroid E) (x : E → R) :
    eval x (M.basisPoly R) = ∑ B ∈ univ.filter (fun B : Finset E => M.IsBase (B : Set E)), ∏ i ∈ B, x i := by
  simp [basisPoly, map_sum, map_prod]

theorem eval_pderiv_basisPoly [DecidableEq E] (M : Matroid E) (x : E → R) (i : E)
    [DecidablePred fun B : Finset E => M.IsBase (B : Set E) ∧ i ∈ B] :
    eval x (pderiv i (M.basisPoly R)) =
      ∑ B ∈ univ.filter (fun B : Finset E => M.IsBase (B : Set E) ∧ i ∈ B), ∏ k ∈ B.erase i, x k := by
  classical
  simp only [basisPoly, map_sum, pderiv_prod_X]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases hB : M.IsBase (B : Set E) <;> by_cases hi : i ∈ B <;> simp [hB, hi, map_prod]

theorem eval_pderiv_pderiv_basisPoly [DecidableEq E] (M : Matroid E) (x : E → R) {i j : E} (hij : i ≠ j)
    [DecidablePred fun B : Finset E => M.IsBase (B : Set E) ∧ i ∈ B ∧ j ∈ B] :
    eval x (pderiv i (pderiv j (M.basisPoly R))) =
      ∑ B ∈ univ.filter (fun B : Finset E => M.IsBase (B : Set E) ∧ i ∈ B ∧ j ∈ B),
        ∏ k ∈ (B.erase j).erase i, x k := by
  classical
  simp only [basisPoly, map_sum, pderiv_prod_X]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases hB : M.IsBase (B : Set E) <;> by_cases hj : j ∈ B <;> by_cases hi : i ∈ B <;>
    simp [hB, hj, hi, pderiv_prod_X, hij, map_prod]

/-! ### Derivatives as differences

The basis generating polynomial has degree at most one in each variable, so its partial derivatives are differences of
values. -/

omit [Fintype E] in
theorem prod_update [DecidableEq E] (B : Finset E) (x : E → R) (i : E) (c : R) :
    ∏ k ∈ B, Function.update x i c k = (if i ∈ B then c else 1) * ∏ k ∈ B.erase i, x k := by
  have h : ∏ k ∈ B.erase i, Function.update x i c k = ∏ k ∈ B.erase i, x k :=
    Finset.prod_congr rfl fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  split_ifs with hi
  · rw [← Finset.mul_prod_erase B _ hi, h, Function.update_self]
  · rw [one_mul, ← h, Finset.erase_eq_of_notMem hi]

theorem eval_pderiv_eq_sub {K : Type*} [CommRing K] [DecidableEq E] (M : Matroid E) (x : E → K) (i : E) :
    eval x (pderiv i (M.basisPoly K)) =
      eval (Function.update x i 1) (M.basisPoly K) - eval (Function.update x i 0) (M.basisPoly K) := by
  classical
  rw [M.eval_pderiv_basisPoly, M.eval_basisPoly, M.eval_basisPoly, ← Finset.sum_sub_distrib, Finset.sum_filter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases hB : M.IsBase (B : Set E) <;> by_cases hi : i ∈ B <;> simp [hB, hi, prod_update]

theorem eval_pderiv_pderiv_eq_sub {K : Type*} [CommRing K] [DecidableEq E] (M : Matroid E) (x : E → K) {i j : E}
    (hij : i ≠ j) : eval x (pderiv i (pderiv j (M.basisPoly K))) =
      eval (Function.update (Function.update x i 1) j 1) (M.basisPoly K) -
      eval (Function.update (Function.update x i 1) j 0) (M.basisPoly K) -
      eval (Function.update (Function.update x i 0) j 1) (M.basisPoly K) +
      eval (Function.update (Function.update x i 0) j 0) (M.basisPoly K) := by
  classical
  simp only [M.eval_pderiv_pderiv_basisPoly _ hij, M.eval_basisPoly, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases hB : M.IsBase (B : Set E) <;> by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;>
    simp [hB, hi, hj, hij, prod_update]

/-! ### The choice of the half-plane does not matter -/

/-- The basis generating polynomial is homogeneous. -/
theorem exists_eval_mul (M : Matroid E) : ∃ r : ℕ, ∀ (c : R) (x : E → R),
    eval (fun i => c * x i) (M.basisPoly R) = c ^ r * eval x (M.basisPoly R) := by
  classical
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  refine ⟨B₀.ncard, fun c x => ?_⟩
  rw [M.eval_basisPoly, M.eval_basisPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  have := (Finset.mem_filter.1 hB).2.ncard_eq_ncard_of_isBase hB₀
  rw [Set.ncard_coe_finset] at this
  rw [Finset.prod_mul_distrib, Finset.prod_const, this]

/-- The half-plane property can be stated with positive real parts (as in Choe, Oxley, Sokal, Wagner) or with positive
imaginary parts. -/
theorem hasHalfPlaneProperty_iff_re (M : Matroid E) :
    M.HasHalfPlaneProperty ↔ ∀ z : E → ℂ, (∀ i, 0 < (z i).re) → eval z (M.basisPoly ℂ) ≠ 0 := by
  obtain ⟨r, hr⟩ := M.exists_eval_mul (R := ℂ)
  constructor
  · intro h z hz h0
    exact h (fun i => Complex.I * z i) (fun i => by simpa using hz i) (by rw [hr, h0, mul_zero])
  · intro h z hz h0
    exact h (fun i => -Complex.I * z i) (fun i => by simpa using hz i) (by rw [hr, h0, mul_zero])

end Matroid
