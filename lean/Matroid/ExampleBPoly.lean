import Matroid.ExampleB

/-!
# The basis generating polynomial of the 17-element positroid

With the value `u` at the line point `0`, `v` at the line point `1`, `x` at the line points `2, ..., 7` and `y` at the
nine free points, the polynomial is
`84 y^3 + 216 x y^2 + 135 x^2 y + (u + v) (36 y^2 + 54 x y) + 9 u v y`.
-/

open Finset MvPolynomial

namespace ExampleB

/-- The bases with `Q` are counted by running through the 680 lists of three elements. -/
theorem card_bases (Q : Finset (Fin 17) → Prop) (q : List (Fin 17) → Bool)
    (h : ∀ (l : List (Fin 17)) (B : Finset (Fin 17)), l.Nodup → B.1 = ↑l → (Q B ↔ q l = true))
    [DecidablePred fun B : Finset (Fin 17) => M.IsBase (B : Set (Fin 17)) ∧ Q B] :
    #(univ.filter fun B : Finset (Fin 17) => M.IsBase (B : Set (Fin 17)) ∧ Q B) =
      (List.sublistsLen 3 (List.finRange 17)).countP fun l => q l && l.any fun i => decide (8 ≤ i.val) := by
  classical
  rw [← card_filter_powersetCard (fun B => Q B ∧ ∃ i ∈ B, 8 ≤ i.val)]
  · congr 1
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ, isBase_iff]
    tauto
  · intro l B hl hB
    have : ∀ e, e ∈ B ↔ e ∈ l := fun e => by rw [← Finset.mem_val, hB, Multiset.mem_coe]
    simp [h l B hl hB, this]

/-- whether `0` and `1` belong to `B`, and the number of elements of `B` among `2, ..., 7` -/
def kind (B : Finset (Fin 17)) : Bool × Bool × ℕ :=
  (decide (0 ∈ B), decide (1 ∈ B), #(B.filter fun i => 2 ≤ i.val ∧ i.val < 8))

/-- the numbers of bases of each kind -/
def table : Bool × Bool × ℕ → ℕ
  | (false, false, 0) => 84
  | (false, false, 1) => 216
  | (false, false, 2) => 135
  | (true, false, 0) => 36
  | (true, false, 1) => 54
  | (false, true, 0) => 36
  | (false, true, 1) => 54
  | (true, true, 0) => 9
  | _ => 0

/-- the possible kinds -/
def kinds : Finset (Bool × Bool × ℕ) := univ ×ˢ univ ×ˢ range 4

open Classical in
theorem counts : ∀ k ∈ kinds, #(univ.filter fun B : Finset (Fin 17) => M.IsBase (B : Set (Fin 17)) ∧ kind B = k) =
    table k := by
  have key : ∀ k : Bool × Bool × ℕ,
      #(univ.filter fun B : Finset (Fin 17) => M.IsBase (B : Set (Fin 17)) ∧ kind B = k) =
      (List.sublistsLen 3 (List.finRange 17)).countP fun l =>
        decide ((decide (0 ∈ l), decide (1 ∈ l), l.countP fun i => decide (2 ≤ i.val ∧ i.val < 8)) = k) &&
          l.any fun i => decide (8 ≤ i.val) := fun k =>
    card_bases _ _ fun l B _ hB => by
      have h1 : ∀ e, e ∈ B ↔ e ∈ l := fun e => by rw [← Finset.mem_val, hB, Multiset.mem_coe]
      have h2 : #(B.filter fun i => 2 ≤ i.val ∧ i.val < 8) =
          l.countP fun i => decide (2 ≤ i.val ∧ i.val < 8) := by
        rw [Finset.card_def, Finset.filter_val, hB, ← Multiset.countP_eq_card_filter, Multiset.coe_countP]
      simp only [kind, h1, h2, decide_eq_true_eq]
  simp only [key]
  decide +kernel

/-- the point with the value `u` at `0`, `v` at `1`, `x` at `2, ..., 7` and `y` at the free points -/
def point {K : Type*} (u v x y : K) (i : Fin 17) : K :=
  if i = 0 then u else if i = 1 then v else if i.val < 8 then x else y

theorem eval_point {K : Type*} [Field K] (u v x y : K) (hy : y ≠ 0) :
    eval (point u v x y) (M.basisPoly K) =
      84 * y ^ 3 + 216 * x * y ^ 2 + 135 * x ^ 2 * y + (u + v) * (36 * y ^ 2 + 54 * x * y) + 9 * u * v * y := by
  classical
  let f : Bool × Bool × ℕ → K := fun k =>
    y ^ 3 * (if k.1 then u / y else 1) * (if k.2.1 then v / y else 1) * (x / y) ^ k.2.2
  have hz : ∀ i : Fin 17, point u v x y i = y * (if i = 0 then u / y else 1) * (if i = 1 then v / y else 1) *
      (if 2 ≤ i.val ∧ i.val < 8 then x / y else 1) := fun i => by
    unfold point
    by_cases h0 : i = 0
    · subst h0; simp; field_simp
    · by_cases h1 : i = 1
      · subst h1; simp; field_simp
      · have h2 : 2 ≤ i.val := by
          have h0' : i.val ≠ 0 := fun h => h0 (Fin.ext h)
          have h1' : i.val ≠ 1 := fun h => h1 (Fin.ext h)
          omega
        by_cases h8 : i.val < 8
        · simp only [h0, h1, h2, h8, ite_true, ite_false, and_self]; field_simp
        · simp [h0, h1, h8]
  have hB3 : ∀ B ∈ univ.filter (fun B : Finset (Fin 17) => M.IsBase (B : Set (Fin 17))), #B = 3 :=
    fun B hB => ((isBase_iff B).1 (mem_filter.1 hB).2).1
  have hprod : ∀ B ∈ univ.filter (fun B : Finset (Fin 17) => M.IsBase (B : Set (Fin 17))),
      ∏ i ∈ B, point u v x y i = f (kind B) := fun B hB => by
    simp only [hz, Finset.prod_mul_distrib, Finset.prod_const, hB3 B hB, Finset.prod_ite_eq', f, kind,
      decide_eq_true_eq, ← Finset.prod_filter]
  have hmaps : ∀ B ∈ univ.filter (fun B : Finset (Fin 17) => M.IsBase (B : Set (Fin 17))), kind B ∈ kinds :=
    fun B hB => by
      have := (Finset.card_filter_le B fun i : Fin 17 => 2 ≤ i.val ∧ i.val < 8).trans (hB3 B hB).le
      simp only [kinds, kind, mem_product, mem_univ, true_and, mem_range]
      omega
  rw [M.eval_basisPoly, Finset.sum_congr rfl hprod, ← Finset.sum_fiberwise_of_maps_to' hmaps f]
  have : ∀ k ∈ kinds, ∑ B ∈ (univ.filter (fun B : Finset (Fin 17) => M.IsBase (B : Set (Fin 17)))).filter
      (fun B => kind B = k), f k = (table k : K) * f k := fun k hk => by
    rw [Finset.sum_const, Finset.filter_filter, counts k hk, nsmul_eq_mul]
  rw [Finset.sum_congr rfl this]
  simp only [kinds, Finset.sum_product, Fintype.sum_bool, Finset.sum_range_succ, Finset.sum_range_zero, table, f]
  simp
  field_simp
  ring

/-- The basis generating polynomial vanishes at a point with all 17 imaginary parts positive: one line point has the
value `-13/21 + 29 i/224`, the other seven `-4/7 + i/28`, and the nine free points `1 + i/16`. -/
theorem not_hasHalfPlaneProperty : ¬ M.HasHalfPlaneProperty := by
  intro h
  have hy : (⟨1, 1 / 16⟩ : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  refine h (point ⟨-13 / 21, 29 / 224⟩ ⟨-4 / 7, 1 / 28⟩ ⟨-4 / 7, 1 / 28⟩ ⟨1, 1 / 16⟩) ?_ ?_
  · intro i; unfold point; split_ifs <;> norm_num
  · rw [eval_point _ _ _ _ hy]
    apply Complex.ext <;> simp [pow_succ] <;> norm_num

/-- The strong Rayleigh inequality fails for the line points `0` and `1` at the point with `0` at these two, `-4/7` at
the other six line points and `1` at the free points: `(36/7)^2 < 9 * 228/49`. -/
theorem not_isStronglyRayleigh : ¬ M.IsStronglyRayleigh := by
  intro h
  have h1 := h (point 0 0 (-4 / 7) 1) 0 1
  have u0 : ∀ c u v x y : ℝ, Function.update (point u v x y) 0 c = point c v x y := fun c u v x y => by
    ext i; by_cases hi : i = 0
    · subst hi; simp [point]
    · simp [point, hi]
  have u1 : ∀ c u v x y : ℝ, Function.update (point u v x y) 1 c = point u c x y := fun c u v x y => by
    ext i; by_cases hi : i = 1
    · subst hi; simp [point]
    · simp [point, hi]
  rw [M.eval_pderiv_pderiv_eq_sub _ (by decide), M.eval_pderiv_eq_sub, M.eval_pderiv_eq_sub] at h1
  simp only [u0, u1, eval_point _ _ _ _ (one_ne_zero : (1 : ℝ) ≠ 0)] at h1
  norm_num at h1

end ExampleB
