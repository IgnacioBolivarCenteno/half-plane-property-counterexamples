import Matroid.Choice
import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# The bicircular matroid and its bases

* `Multigraph.bicircularMatroid G`: the edge sets with at most one cycle in each component are the independent sets of
  a matroid (`bicircularMatroid_isBicircularOf`).
* `Matroid.IsBicircularOf.isBase_iff`: if `G` is connected and has a cycle, the bases are the spanning edge sets in
  which every component has exactly one cycle.
* `Matroid.IsBicircularOf.isBase_iff_card`: if there is one independent set with as many edges as there are vertices,
  the bases are the sets with an injective choice of ends and as many edges as vertices. This is what is counted.
-/

namespace Multigraph

variable {V E : Type*} {G : Multigraph V E}

theorem hasChoice_insert {I : Set E} {φ : E → V} (h1 : ∀ e ∈ I, φ e ∈ G.ends e) (h2 : Set.InjOn φ I) {g : E} {s : V}
    (hs : s ∈ G.ends g) (h3 : ∀ e ∈ I, φ e ≠ s) : G.HasChoice (insert g I) := by
  classical
  by_cases hg : g ∈ I
  · rw [Set.insert_eq_of_mem hg]; exact ⟨φ, h1, h2⟩
  have hne : ∀ e ∈ I, e ≠ g := fun e he h => hg (h ▸ he)
  refine ⟨Function.update φ g s, ?_, ?_⟩
  · rintro e (rfl | he)
    · simpa using hs
    · rw [Function.update_of_ne (hne e he)]; exact h1 e he
  · rintro a (rfl | ha) b (rfl | hb) hab
    · rfl
    · rw [Function.update_self, Function.update_of_ne (hne b hb)] at hab; exact absurd hab.symm (h3 b hb)
    · rw [Function.update_self, Function.update_of_ne (hne a ha)] at hab; exact absurd hab (h3 a ha)
    · rw [Function.update_of_ne (hne a ha), Function.update_of_ne (hne b hb)] at hab; exact h2 ha hb hab

/-- The exchange axiom. Induction on the number of common edges at which the two choices differ. -/
theorem choice_augment [Finite E] {I J : Set E} {ψ : E → V} (h1 : ∀ e ∈ J, ψ e ∈ G.ends e) (h2 : Set.InjOn ψ J)
    (hlt : I.ncard < J.ncard) : ∀ (N : ℕ) (φ : E → V), {e ∈ I ∩ J | φ e ≠ ψ e}.ncard = N →
      (∀ e ∈ I, φ e ∈ G.ends e) → Set.InjOn φ I → ∃ e ∈ J, e ∉ I ∧ G.HasChoice (insert e I) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro φ hN h3 h4
  have : ∃ v ∈ ψ '' J, v ∉ φ '' I := by
    apply Set.exists_mem_notMem_of_ncard_lt_ncard _ (Set.toFinite _)
    rwa [h4.ncard_image, h2.ncard_image]
  obtain ⟨_, ⟨e, he, rfl⟩, hv⟩ := this
  have hv' : ∀ g ∈ I, φ g ≠ ψ e := fun g hg h => hv ⟨g, hg, h⟩
  by_cases heI : e ∈ I
  · refine ih _ ?_ (Function.update φ e (ψ e)) rfl ?_ ?_
    · rw [← hN]
      refine Set.ncard_lt_ncard ⟨?_, ?_⟩ (Set.toFinite _)
      · rintro g ⟨hg, hne⟩
        refine ⟨hg, ?_⟩
        by_cases hge : g = e
        · subst hge; simp at hne
        · simpa [hge] using hne
      · intro h
        have := (h (⟨⟨heI, he⟩, hv' e heI⟩ : e ∈ {e ∈ I ∩ J | φ e ≠ ψ e})).2
        simp at this
    · intro g hg
      by_cases hge : g = e
      · subst hge; simpa using h1 g he
      · simpa [hge] using h3 g hg
    · intro a ha b hb hab
      by_cases hae : a = e <;> by_cases hbe : b = e
      · rw [hae, hbe]
      · subst hae; rw [Function.update_self, Function.update_of_ne hbe] at hab; exact absurd hab.symm (hv' b hb)
      · subst hbe; rw [Function.update_self, Function.update_of_ne hae] at hab; exact absurd hab (hv' a ha)
      · rw [Function.update_of_ne hae, Function.update_of_ne hbe] at hab; exact h4 ha hb hab
  · exact ⟨e, he, heI, hasChoice_insert h3 h4 (h1 e he) hv'⟩

/-- The bicircular matroid of a multigraph with finitely many edges. -/
def bicircularMatroid (G : Multigraph V E) [Finite E] : Matroid E :=
  (IndepMatroid.ofFinite (E := Set.univ) Set.finite_univ G.BicircularIndep
    (bicircularIndep_iff.2 ⟨fun e => (G.ends e).out.1, by simp, by simp⟩)
    (fun _ _ h hIJ => h.mono hIJ)
    (fun I J hI hJ hlt => by
      obtain ⟨φ, h1, h2⟩ := bicircularIndep_iff.1 hI
      obtain ⟨ψ, h3, h4⟩ := bicircularIndep_iff.1 hJ
      obtain ⟨e, he, heI, h⟩ := choice_augment h3 h4 hlt _ φ rfl h1 h2
      exact ⟨e, he, heI, bicircularIndep_iff.2 h⟩)
    (fun _ _ => Set.subset_univ _)).matroid

theorem bicircularMatroid_isBicircularOf (G : Multigraph V E) [Finite E] : G.bicircularMatroid.IsBicircularOf G where
  ground := rfl
  indep_iff _ := Iff.rfl

theorem HasChoice.ncard_le [Finite V] {I : Set E} (h : G.HasChoice I) : I.ncard ≤ Nat.card V := by
  obtain ⟨φ, -, h2⟩ := h
  rw [← h2.ncard_image, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- Exactly one cycle in every component: the same as an injective choice of ends and as many edges as vertices. -/
theorem spanningUnicyclic_iff [Finite E] [Finite V] {B : Set E} :
    G.SpanningUnicyclic B ↔ G.HasChoice B ∧ B.ncard = Nat.card V := by
  constructor
  · intro h
    have hB : G.BicircularIndep B := by
      rintro C C' hC hC' h1 h2 ⟨u, hu, w, hw, huw⟩
      exact (h w).unique ⟨hC, h1, u, hu, huw.symm⟩ ⟨hC', h2, w, hw, Joined.refl _ _⟩
    have hB' := bicircularIndep_iff.1 hB
    refine ⟨hB', ?_⟩
    obtain ⟨φ, h1, h2⟩ := hB'
    have : φ '' B = Set.univ := by
      ext w
      simp only [Set.mem_univ, iff_true]
      obtain ⟨C, ⟨hC, hCc, u, hu, huw⟩, -⟩ := h w
      exact chosen_of_joined h1 h2 hC hCc hu huw.symm
    rw [← h2.ncard_image, this, Set.ncard_univ]
  · rintro ⟨h, hcard⟩ w
    have hB := bicircularIndep_iff.2 h
    have hex : ∃ C, C ⊆ B ∧ G.IsCycle C ∧ ∃ u ∈ G.verts C, G.Joined B w u := by
      by_contra hno
      obtain ⟨φ, h1, h2, h3⟩ := exists_choice_avoiding _ B rfl hB {w}
        (by rintro _ rfl C hC hCc u hu huw; exact hno ⟨C, hC, hCc, u, hu, huw.symm⟩)
        (by rintro _ rfl _ rfl _; rfl)
      have : (φ '' B).ncard < (Set.univ : Set V).ncard := by
        refine Set.ncard_lt_ncard ⟨Set.subset_univ _, fun h => ?_⟩ (Set.toFinite _)
        obtain ⟨e, he, hew⟩ := h (Set.mem_univ w)
        exact h3 e he hew
      rw [h2.ncard_image, Set.ncard_univ, hcard] at this
      exact lt_irrefl _ this
    obtain ⟨C, hC, hCc, u, hu, huw⟩ := hex
    refine ⟨C, ⟨hC, hCc, u, hu, huw⟩, ?_⟩
    rintro C' ⟨hC', hCc', u', hu', huw'⟩
    exact hB C' C hC' hC hCc' hCc ⟨u', hu', u, hu, huw'.symm.trans huw⟩

end Multigraph

namespace Matroid.IsBicircularOf

open Multigraph

variable {V E : Type*} {G : Multigraph V E} {M : Matroid E}

/-- If some independent set has as many edges as there are vertices, the bases are the independent sets of that size. -/
theorem isBase_iff_card [Finite E] [Finite V] (h : M.IsBicircularOf G) {B₀ : Set E} (h₀ : G.HasChoice B₀)
    (hc : B₀.ncard = Nat.card V) {B : Set E} : M.IsBase B ↔ G.HasChoice B ∧ B.ncard = Nat.card V := by
  have key : ∀ B : Set E, G.HasChoice B ∧ B.ncard = Nat.card V → M.IsBase B := by
    rintro B ⟨hB, hBc⟩
    rw [isBase_iff_maximal_indep]
    refine ⟨(h.indep_iff B).2 (bicircularIndep_iff.2 hB), fun J hJ hBJ => ?_⟩
    have := (bicircularIndep_iff.1 ((h.indep_iff J).1 hJ)).ncard_le
    exact (Set.eq_of_subset_of_ncard_le hBJ (by omega) (Set.toFinite _)).ge
  refine ⟨fun hB => ⟨bicircularIndep_iff.1 ((h.indep_iff B).1 hB.indep), ?_⟩, key B⟩
  rw [← hc]
  exact hB.ncard_eq_ncard_of_isBase (key B₀ ⟨h₀, hc⟩)

/-- If `G` is connected and has a cycle, the bases of its bicircular matroid are the spanning edge sets in which every
component has exactly one cycle. -/
theorem isBase_iff [Finite E] [Finite V] (h : M.IsBicircularOf G) (hconn : ∀ u w, G.Joined Set.univ u w)
    (hcyc : ∃ C, G.IsCycle C) {B : Set E} : M.IsBase B ↔ G.SpanningUnicyclic B := by
  have key : ∀ B, M.IsBase B → G.SpanningUnicyclic B := by
    intro B hB w
    have hBi := (h.indep_iff B).1 hB.indep
    have hex : ∃ C, C ⊆ B ∧ G.IsCycle C ∧ ∃ u ∈ G.verts C, G.Joined B w u := by
      by_contra hno
      -- every edge that touches the component of `w` is in `B`
      have h1 : ∀ g : E, ∀ u ∈ G.ends g, G.Joined B w u → g ∈ B := fun g u hu hwu => by
        obtain ⟨φ, h1, h2, h3⟩ := exists_choice_avoiding _ B rfl hBi {u}
          (by rintro _ rfl C hC hCc x hx hxu; exact hno ⟨C, hC, hCc, x, hx, hwu.trans hxu.symm⟩)
          (by rintro _ rfl _ rfl _; rfl)
        have h4 : M.Indep (insert g B) :=
          (h.indep_iff _).2 (bicircularIndep_iff.2 (hasChoice_insert h1 h2 hu fun e he => h3 e he))
        rw [hB.eq_of_subset_indep h4 (Set.subset_insert _ _)]
        exact Set.mem_insert _ _
      have h2 : ∀ u, G.Joined B w u := fun u =>
        (hconn w u).closed (P := G.Joined B w)
          (fun g _ a b hab ha => ha.trans (joined_of_edge (h1 g a (by simp [hab]) ha) hab)) (Joined.refl _ _)
      obtain ⟨C, hC⟩ := hcyc
      have h3 : C ⊆ B := fun g _ => h1 g _ (Sym2.out_fst_mem _) (h2 _)
      have h4 : ∃ u, u ∈ G.verts C := by
        obtain ⟨n, v, e, -, -, -, rfl⟩ := hC
        exact ⟨_, e 0, Set.mem_range_self 0, Sym2.out_fst_mem _⟩
      obtain ⟨u, hu⟩ := h4
      exact hno ⟨C, h3, hC, u, hu, h2 u⟩
    obtain ⟨C, hC, hCc, u, hu, huw⟩ := hex
    refine ⟨C, ⟨hC, hCc, u, hu, huw⟩, ?_⟩
    rintro C' ⟨hC', hCc', u', hu', huw'⟩
    exact hBi C' C hC' hC hCc' hCc ⟨u', hu', u, hu, huw'.symm.trans huw⟩
  refine ⟨key B, fun hB => ?_⟩
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  have h0 := spanningUnicyclic_iff.1 (key B₀ hB₀)
  exact (h.isBase_iff_card h0.1 h0.2).2 (spanningUnicyclic_iff.1 hB)

end Matroid.IsBicircularOf
