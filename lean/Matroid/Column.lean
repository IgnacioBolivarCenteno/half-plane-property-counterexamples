import Matroid.Defs
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Sort

/-!
# The matroid of the columns of a real matrix

`Matroid.exists_isColumnMatroidOf`: if some maximal minor of the `k × n` matrix `A` is not zero, then the sets of `k`
columns with nonzero minor are the bases of a matroid.
-/

namespace Matroid

variable {k n : ℕ}

/-- The sets of independent columns satisfy the exchange axiom. -/
theorem column_augment (w : Fin n → Fin k → ℝ) {I J : Set (Fin n)} (hI : LinearIndepOn ℝ w I)
    (hJ : LinearIndepOn ℝ w J) (hlt : I.ncard < J.ncard) : ∃ e ∈ J, e ∉ I ∧ LinearIndepOn ℝ w (insert e I) := by
  classical
  have hrank : ∀ I : Set (Fin n), LinearIndepOn ℝ w I → Module.finrank ℝ (Submodule.span ℝ (w '' I)) = I.ncard := by
    intro I hI
    have := finrank_span_eq_card (R := ℝ) (b := fun x : I => w x) hI
    rw [Set.image_eq_range, this, ← Nat.card_eq_fintype_card]
    rfl
  by_contra hno
  have h1 : w '' J ⊆ Submodule.span ℝ (w '' I) := by
    rintro _ ⟨e, he, rfl⟩
    by_cases heI : e ∈ I
    · exact Submodule.subset_span ⟨e, heI, rfl⟩
    · by_contra hsp
      exact hno ⟨e, he, heI, hI.insert hsp⟩
  have h2 := Submodule.finrank_mono (Submodule.span_le.2 h1)
  rw [hrank I hI, hrank J hJ] at h2
  omega

theorem linearIndepOn_range_iff_det (A : Matrix (Fin k) (Fin n) ℝ) (s : Fin k ↪o Fin n) :
    LinearIndepOn ℝ A.col (Set.range s) ↔ (A.submatrix id s).det ≠ 0 := by
  rw [linearIndepOn_range_iff s.injective, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_col_iff_isUnit]
  rfl

theorem exists_isColumnMatroidOf (A : Matrix (Fin k) (Fin n) ℝ) (s₀ : Fin k ↪o Fin n)
    (h₀ : (A.submatrix id s₀).det ≠ 0) : ∃ M : Matroid (Fin n), M.IsColumnMatroidOf A := by
  classical
  let M : Matroid (Fin n) := (IndepMatroid.ofFinite (E := Set.univ) Set.finite_univ (fun I => LinearIndepOn ℝ A.col I)
    (linearIndepOn_empty ℝ _) (fun _ _ h hIJ => h.mono hIJ) (fun I J hI hJ hlt => column_augment _ hI hJ hlt)
    (fun _ _ => Set.subset_univ _)).matroid
  have hM : ∀ I, M.Indep I ↔ LinearIndepOn ℝ A.col I := fun _ => Iff.rfl
  have hcard : ∀ s : Fin k ↪o Fin n, (Set.range s).ncard = k := fun s => by
    rw [← Set.image_univ, s.injective.injOn.ncard_image, Set.ncard_univ, Nat.card_fin]
  have hle : ∀ I, M.Indep I → I.ncard ≤ k := fun I hI => by
    have := LinearIndependent.fintype_card_le_finrank (R := ℝ) (b := fun x : I => A.col x) ((hM I).1 hI)
    rw [← Nat.card_eq_fintype_card, Module.finrank_fin_fun] at this
    exact this
  have hbase : ∀ B, M.Indep B → B.ncard = k → M.IsBase B := fun B hB hBk => by
    rw [isBase_iff_maximal_indep]
    exact ⟨hB, fun J hJ hBJ => (Set.eq_of_subset_of_ncard_le hBJ (by have := hle J hJ; omega) (Set.toFinite _)).ge⟩
  have hB₀ := hbase _ ((hM _).2 ((linearIndepOn_range_iff_det A s₀).2 h₀)) (hcard s₀)
  refine ⟨M, rfl, fun B => ⟨fun hB => ?_, ?_⟩⟩
  · have hBk : B.toFinset.card = k := by
      rw [← Set.ncard_eq_toFinset_card', ← hcard s₀]; exact hB.ncard_eq_ncard_of_isBase hB₀
    have hr : B = Set.range (B.toFinset.orderEmbOfFin hBk) := by rw [Finset.range_orderEmbOfFin]; simp
    refine ⟨_, hr, ?_⟩
    rw [← linearIndepOn_range_iff_det, ← hr]
    exact (hM B).1 hB.indep
  · rintro ⟨s, rfl, hs⟩
    exact hbase _ ((hM _).2 ((linearIndepOn_range_iff_det A s).2 hs)) (hcard s)

end Matroid
