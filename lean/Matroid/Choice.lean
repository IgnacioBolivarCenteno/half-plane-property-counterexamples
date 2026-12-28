import Matroid.Defs
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Every component has at most one cycle if and only if each edge can choose one of its ends, all choices different

`Multigraph.bicircularIndep_iff`: for a finite edge set, `BicircularIndep I` (the definition by cycles and components)
is the same as `HasChoice I` (an injective choice of an end for each edge of `I`). This is the encoding used for
counting; it also gives the exchange axiom, so that the bicircular matroid is a matroid.
-/

namespace Multigraph

variable {V E : Type*} (G : Multigraph V E)

/-- Each edge of `I` can choose one of its ends so that different edges choose different vertices. -/
def HasChoice (I : Set E) : Prop := ∃ φ : E → V, (∀ e ∈ I, φ e ∈ G.ends e) ∧ Set.InjOn φ I

variable {G}

theorem HasChoice.mono {I J : Set E} (h : G.HasChoice J) (hIJ : I ⊆ J) : G.HasChoice I := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨φ, fun e he => h1 e (hIJ he), h2.mono hIJ⟩

/-! ### Joined vertices -/

theorem Joined.mono {I J : Set E} (hIJ : I ⊆ J) {u w : V} (h : G.Joined I u w) : G.Joined J u w :=
  SimpleGraph.Reachable.mono
    (show G.skeleton I ≤ G.skeleton J from fun _ _ hab => ⟨hab.1, hab.2.imp fun _ he => ⟨hIJ he.1, he.2⟩⟩) h

theorem Joined.refl (I : Set E) (u : V) : G.Joined I u u := SimpleGraph.Reachable.refl _

theorem Joined.symm {I : Set E} {u w : V} (h : G.Joined I u w) : G.Joined I w u := SimpleGraph.Reachable.symm h

theorem Joined.trans {I : Set E} {u v w : V} (h : G.Joined I u v) (h' : G.Joined I v w) : G.Joined I u w :=
  SimpleGraph.Reachable.trans h h'

theorem joined_of_edge {I : Set E} {g : E} (hg : g ∈ I) {u w : V} (h : G.ends g = s(u, w)) : G.Joined I u w := by
  by_cases huw : u = w
  · subst huw; exact Joined.refl _ _
  · exact SimpleGraph.Adj.reachable ⟨huw, g, hg, h⟩

/-- Induction along a walk: a property that passes along the edges of `I` holds for all joined vertices. -/
theorem Joined.closed {I : Set E} {P : V → Prop} (hP : ∀ g ∈ I, ∀ u w, G.ends g = s(u, w) → P u → P w)
    {u w : V} (h : G.Joined I u w) (hu : P u) : P w := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | cons hab _ ih => obtain ⟨_, g, hg, he⟩ := hab; exact ih (hP g hg _ _ he hu)

theorem mem_verts_of_edge {C : Set E} {g : E} (hg : g ∈ C) {u w : V} (h : G.ends g = s(u, w)) :
    u ∈ G.verts C ∧ w ∈ G.verts C :=
  ⟨⟨g, hg, by simp [h]⟩, ⟨g, hg, by simp [h]⟩⟩

theorem BicircularIndep.mono {I J : Set E} (h : G.BicircularIndep J) (hIJ : I ⊆ J) : G.BicircularIndep I :=
  fun C C' hC hC' h1 h2 ⟨u, hu, w, hw, huw⟩ =>
    h C C' (hC.trans hIJ) (hC'.trans hIJ) h1 h2 ⟨u, hu, w, hw, huw.mono hIJ⟩

/-! ### An injective choice excludes two cycles in one component -/

/-- On a cycle an injective choice hits every vertex. In coordinates: `φ (e i) = v (ψ i)` for a bijection `ψ` of the
indices with `ψ i = i` or `ψ i = i + 1`. -/
theorem cycle_choice {n : ℕ} {v : Fin (n + 1) → V} {e : Fin (n + 1) → E} (he : Function.Injective e)
    (h : ∀ i, G.ends (e i) = s(v i, v (i + 1))) {φ : E → V} (h1 : ∀ i, φ (e i) ∈ G.ends (e i))
    (h2 : Set.InjOn φ (Set.range e)) :
    ∃ ψ : Fin (n + 1) → Fin (n + 1), Function.Bijective ψ ∧ (∀ i, φ (e i) = v (ψ i)) ∧
      ∀ i, ψ i = i ∨ ψ i = i + 1 := by
  have h3 : ∀ i, ∃ j, φ (e i) = v j ∧ (j = i ∨ j = i + 1) := fun i => by
    have := h1 i
    rw [h i, Sym2.mem_iff] at this
    rcases this with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  choose ψ hψ hψ' using h3
  refine ⟨ψ, Finite.injective_iff_bijective.1 fun i j hij => ?_, hψ, hψ'⟩
  exact he (h2 (Set.mem_range_self i) (Set.mem_range_self j) (by rw [hψ, hψ, hij]))

theorem IsCycle.verts_subset_image {C : Set E} (hC : G.IsCycle C) {φ : E → V} (h1 : ∀ e ∈ C, φ e ∈ G.ends e)
    (h2 : Set.InjOn φ C) {u : V} (hu : u ∈ G.verts C) : ∃ g ∈ C, φ g = u := by
  obtain ⟨n, v, e, -, he, h, rfl⟩ := hC
  obtain ⟨ψ, hψ, hφ, -⟩ := cycle_choice he h (fun i => h1 _ (Set.mem_range_self i)) h2
  obtain ⟨_, ⟨i, rfl⟩, hu⟩ := hu
  have : ∃ j, u = v j := by
    rw [h i, Sym2.mem_iff] at hu
    rcases hu with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨j, rfl⟩ := this
  obtain ⟨k, rfl⟩ := hψ.2 j
  exact ⟨e k, Set.mem_range_self k, hφ k⟩

/-- Two cycles that share a vertex are equal, if `I` has an injective choice. -/
theorem cycle_subset_of_common {I C C' : Set E} {φ : E → V} (h1 : ∀ e ∈ I, φ e ∈ G.ends e) (h2 : Set.InjOn φ I)
    (hCI : C ⊆ I) (hCI' : C' ⊆ I) (hC : G.IsCycle C) (hC' : G.IsCycle C') {u : V} (hu : u ∈ G.verts C)
    (hu' : u ∈ G.verts C') : C ⊆ C' := by
  classical
  obtain ⟨n, v, e, -, he, h, rfl⟩ := hC
  obtain ⟨ψ, hψ, hφ, hψ'⟩ := cycle_choice he h (fun i => h1 _ (hCI (Set.mem_range_self i))) (h2.mono hCI)
  -- an edge of `I` whose chosen vertex is on `C'` belongs to `C'`
  have key : ∀ i, v (ψ i) ∈ G.verts C' → e i ∈ C' := fun i hi => by
    obtain ⟨g, hg, hgv⟩ := hC'.verts_subset_image (fun e he => h1 e (hCI' he)) (h2.mono hCI') hi
    have : e i = g := h2 (hCI (Set.mem_range_self i)) (hCI' hg) ((hφ i).trans hgv.symm)
    exact this ▸ hg
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i => v i ∈ G.verts C'
  let T : Finset (Fin (n + 1)) := Finset.univ.filter fun i => v (ψ i) ∈ G.verts C'
  have hTS : T ⊆ S := fun i hi => by
    simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (mem_verts_of_edge (key i hi) (h i)).1
  have hcard : T.card = S.card := by
    refine Finset.card_bij (fun i _ => ψ i) ?_ (fun i _ j _ hij => hψ.1 hij) ?_
    · intro i hi; simpa [T, S] using hi
    · intro j hj
      obtain ⟨i, rfl⟩ := hψ.2 j
      exact ⟨i, by simpa [T, S] using hj, rfl⟩
  have hTS' : T = S := Finset.eq_of_subset_of_card_le hTS hcard.ge
  have step : ∀ i, v i ∈ G.verts C' → v (i + 1) ∈ G.verts C' := fun i hi => by
    have : i ∈ T := hTS' ▸ (by simpa [S] using hi : i ∈ S)
    exact (mem_verts_of_edge (key i (by simpa [T] using this)) (h i)).2
  obtain ⟨_, ⟨i, rfl⟩, hui⟩ := hu
  have : ∃ j, u = v j := by
    rw [h i, Sym2.mem_iff] at hui
    rcases hui with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨j, rfl⟩ := this
  have all : ∀ k : Fin (n + 1), v (j + k) ∈ G.verts C' := fun k => by
    induction k using Fin.induction with
    | zero => simpa using hu'
    | succ k ih => have := step _ ih; rwa [add_assoc, Fin.coeSucc_eq_succ] at this
  have all' : ∀ i, v i ∈ G.verts C' := fun i => by
    have := all (i - j)
    rwa [add_sub_cancel] at this
  rintro _ ⟨i, rfl⟩
  exact key i (all' _)

/-- The vertices reached from the cycle `C` by edges that point away from it (each edge chooses its far end). -/
inductive Away (G : Multigraph V E) (I C : Set E) (φ : E → V) : V → Prop
  | base {u : V} (hu : u ∈ G.verts C) : Away G I C φ u
  | step {w v : V} (hw : Away G I C φ w) {g : E} (hg : g ∈ I) (h : G.ends g = s(w, v)) (hφ : φ g = v) :
      Away G I C φ v

theorem Away.closed {I C : Set E} {φ : E → V} (h1 : ∀ e ∈ I, φ e ∈ G.ends e) (h2 : Set.InjOn φ I)
    (hCI : C ⊆ I) (hC : G.IsCycle C) {w : V} (hw : Away G I C φ w) {g : E} (hg : g ∈ I) {v : V}
    (h : G.ends g = s(w, v)) : Away G I C φ v := by
  have hφ := h1 g hg
  rw [h, Sym2.mem_iff] at hφ
  rcases hφ with hφ | hφ
  · cases hw with
    | base hu =>
      obtain ⟨g', hg', hgu⟩ := hC.verts_subset_image (fun e he => h1 e (hCI he)) (h2.mono hCI) hu
      have : g' = g := h2 (hCI hg') hg (hgu.trans hφ.symm)
      exact Away.base (mem_verts_of_edge (this ▸ hg') h).2
    | @step w' _ hw' g' hg' h' hφ' =>
      have : g' = g := h2 hg' hg (hφ'.trans hφ.symm)
      subst this
      rw [h', Sym2.eq_iff] at h
      rcases h with ⟨h3, h4⟩ | ⟨h3, -⟩
      · exact h4 ▸ Away.step hw' hg' h' hφ'
      · exact h3 ▸ hw'
  · exact Away.step hw hg h hφ

/-- In a component with a cycle every vertex is chosen by some edge. -/
theorem chosen_of_joined {I C : Set E} {φ : E → V} (h1 : ∀ e ∈ I, φ e ∈ G.ends e) (h2 : Set.InjOn φ I)
    (hCI : C ⊆ I) (hC : G.IsCycle C) {u w : V} (hu : u ∈ G.verts C) (huw : G.Joined I u w) :
    ∃ g ∈ I, φ g = w := by
  have : Away G I C φ w :=
    huw.closed (P := Away G I C φ) (fun g hg a b h ha => ha.closed h1 h2 hCI hC hg h) (Away.base hu)
  cases this with
  | base hu =>
    obtain ⟨g, hg, h⟩ := hC.verts_subset_image (fun e he => h1 e (hCI he)) (h2.mono hCI) hu
    exact ⟨g, hCI hg, h⟩
  | step _ hg _ hφ => exact ⟨_, hg, hφ⟩

theorem HasChoice.bicircularIndep {I : Set E} (hI : G.HasChoice I) : G.BicircularIndep I := by
  obtain ⟨φ, h1, h2⟩ := hI
  rintro C C' hCI hCI' hC hC' ⟨u, hu, w, hw, huw⟩
  have haway : Away G I C φ w :=
    huw.closed (P := Away G I C φ) (fun g hg a b h ha => ha.closed h1 h2 hCI hC hg h) (Away.base hu)
  -- going back along the chain gives a common vertex
  have : ∀ w, Away G I C φ w → w ∈ G.verts C' → ∃ x ∈ G.verts C, x ∈ G.verts C' := fun w hw => by
    induction hw with
    | base hu => exact fun hw => ⟨_, hu, hw⟩
    | step _ hg h hφ ih =>
      intro hv
      obtain ⟨g', hg', hgv⟩ := hC'.verts_subset_image (fun e he => h1 e (hCI' he)) (h2.mono hCI') hv
      have := h2 (hCI' hg') hg (hgv.trans hφ.symm)
      exact ih (mem_verts_of_edge (this ▸ hg') h).1
  obtain ⟨x, hx, hx'⟩ := this w haway hw
  exact (cycle_subset_of_common h1 h2 hCI hCI' hC hC' hx hx').antisymm
    (cycle_subset_of_common h1 h2 hCI' hCI hC' hC hx' hx)

/-! ### At most one cycle in each component gives an injective choice -/

/-- If the ends of `e` are joined by edges of `J` and `e` is not in `J`, then `e` closes a cycle. -/
theorem exists_cycle {J : Set E} {e : E} (he : e ∉ J) {r s : V} (h : G.ends e = s(r, s)) (hrs : G.Joined J r s) :
    ∃ C ⊆ insert e J, G.IsCycle C ∧ e ∈ C ∧ r ∈ G.verts C := by
  classical
  obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_isPath hrs
  have hstep : ∀ i : ℕ, ∃ g, i < p.length → g ∈ J ∧ G.ends g = s(p.getVert i, p.getVert (i + 1)) := fun i => by
    by_cases hi : i < p.length
    · obtain ⟨g, hg⟩ := (p.adj_getVert_succ hi).2
      exact ⟨g, fun _ => hg⟩
    · exact ⟨e, fun h => absurd h hi⟩
  choose g hg' using hstep
  have hgJ : ∀ i, i < p.length → g i ∈ J := fun i hi => (hg' i hi).1
  have hg : ∀ i, i < p.length → G.ends (g i) = s(p.getVert i, p.getVert (i + 1)) := fun i hi => (hg' i hi).2
  let f : Fin (p.length + 1) → E := fun i => if i.val < p.length then g i.val else e
  have hf : ∀ i, f i ∈ insert e J := fun i => by
    by_cases hi : i.val < p.length
    · simp only [f, hi, ite_true]; exact Or.inr (hgJ _ hi)
    · simp only [f, hi, ite_false]; exact Or.inl rfl
  have hinj := hp.getVert_injOn
  have hlast : f (Fin.last _) = e := by simp [f]
  refine ⟨Set.range f, by rintro _ ⟨i, rfl⟩; exact hf i,
    ⟨p.length, fun i => p.getVert i.val, f, ?_, ?_, ?_, rfl⟩, ⟨Fin.last _, hlast⟩,
    ⟨e, ⟨Fin.last _, hlast⟩, by simp [h]⟩⟩
  · intro i j hij
    exact Fin.ext (hinj (show i.val ≤ p.length by omega) (show j.val ≤ p.length by omega) hij)
  · intro i j hij
    by_cases hi : i.val < p.length <;> by_cases hj : j.val < p.length
    · simp only [f, hi, hj, ite_true] at hij
      have h1 := hg _ hi
      rw [hij, hg _ hj, Sym2.eq_iff] at h1
      rcases h1 with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact Fin.ext (hinj (show i.val ≤ p.length by omega) (show j.val ≤ p.length by omega) h1.symm)
      · have h3 := hinj (show j.val ≤ p.length by omega) (show i.val + 1 ≤ p.length by omega) h1
        have h4 := hinj (show j.val + 1 ≤ p.length by omega) (show i.val ≤ p.length by omega) h2
        omega
    · simp only [f, hi, hj, ite_true, ite_false] at hij
      exact absurd (hij ▸ hgJ _ hi) he
    · simp only [f, hi, hj, ite_true, ite_false] at hij
      exact absurd (hij ▸ hgJ _ hj) he
    · exact Fin.ext (by omega)
  · intro i
    by_cases hi : i.val < p.length
    · have : (i + 1).val = i.val + 1 := Fin.val_add_one_of_lt (Fin.lt_def.2 (by simpa using hi))
      simp only [f, hi, ite_true, this]
      exact hg _ hi
    · have hil : i = Fin.last _ := Fin.ext (by simp; omega)
      subst hil
      simp only [hlast, Fin.last_add_one]
      simp [h]

/-- The induction: for a set `R` of roots in different components without cycles there is an injective choice that
avoids `R`. -/
theorem exists_choice_avoiding [Finite E] : ∀ (N : ℕ) (I : Set E), I.ncard = N → G.BicircularIndep I → ∀ R : Set V,
    (∀ r ∈ R, ∀ C ⊆ I, G.IsCycle C → ∀ u ∈ G.verts C, ¬ G.Joined I u r) →
    (∀ r ∈ R, ∀ r' ∈ R, G.Joined I r r' → r = r') →
    ∃ φ : E → V, (∀ e ∈ I, φ e ∈ G.ends e) ∧ Set.InjOn φ I ∧ ∀ e ∈ I, φ e ∉ R := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro I hN hI
  have hlt : ∀ e ∈ I, (I \ {e}).ncard < N := fun e he => hN ▸ Set.ncard_sdiff_singleton_lt_of_mem he
  have hins : ∀ e ∈ I, insert e (I \ {e}) = I := fun e he => by
    ext x; by_cases hx : x = e <;> simp [hx, he]
  -- extend a choice on `I \ {e}` that avoids `s` by `e ↦ s`
  have extend : ∀ e ∈ I, ∀ s ∈ G.ends e, ∀ φ : E → V, (∀ g ∈ I \ {e}, φ g ∈ G.ends g) → Set.InjOn φ (I \ {e}) →
      (∀ g ∈ I \ {e}, φ g ≠ s) →
      (∀ g ∈ I, Function.update φ e s g ∈ G.ends g) ∧ Set.InjOn (Function.update φ e s) I := by
    intro e he s hs φ h1 h2 h3
    refine ⟨fun g hg => ?_, fun a ha b hb hab => ?_⟩
    · by_cases hge : g = e
      · subst hge; simpa using hs
      · simpa [hge] using h1 g ⟨hg, hge⟩
    · by_cases hae : a = e <;> by_cases hbe : b = e
      · rw [hae, hbe]
      · subst hae; simp only [Function.update_self, Function.update_of_ne hbe] at hab
        exact absurd hab.symm (h3 b ⟨hb, hbe⟩)
      · subst hbe; simp only [Function.update_self, Function.update_of_ne hae] at hab
        exact absurd hab (h3 a ⟨ha, hae⟩)
      · simp only [Function.update_of_ne hae, Function.update_of_ne hbe] at hab
        exact h2 ⟨ha, hae⟩ ⟨hb, hbe⟩ hab
  -- first case: some root is touched by an edge
  have case1 : ∀ R : Set V, (∀ r ∈ R, ∀ C ⊆ I, G.IsCycle C → ∀ u ∈ G.verts C, ¬ G.Joined I u r) →
      (∀ r ∈ R, ∀ r' ∈ R, G.Joined I r r' → r = r') → (∃ r ∈ R, ∃ e ∈ I, r ∈ G.ends e) →
      ∃ φ : E → V, (∀ e ∈ I, φ e ∈ G.ends e) ∧ Set.InjOn φ I ∧ ∀ e ∈ I, φ e ∉ R := by
    rintro R hR1 hR2 ⟨r, hr, e, he, hre⟩
    obtain ⟨s, hs⟩ := Sym2.mem_iff_exists.1 hre
    have hsub : I \ {e} ⊆ I := Set.sdiff_subset
    have hjoin : G.Joined I r s := joined_of_edge he hs
    have hnot : ¬ G.Joined (I \ {e}) r s := fun h => by
      obtain ⟨C, hC, hC', -, hrC⟩ := exists_cycle (J := I \ {e}) (fun h => h.2 rfl) hs h
      exact hR1 r hr C (hins e he ▸ hC) hC' r hrC (Joined.refl _ _)
    have hsR : s ∉ R := fun h => hnot (hR2 r hr s h hjoin ▸ Joined.refl _ _)
    obtain ⟨φ, h1, h2, h3⟩ := ih _ (hlt e he) (I \ {e}) rfl (hI.mono hsub) (insert s R)
      (by
        rintro r' (rfl | hr') C hC hC' u hu huj
        · exact hR1 r hr C (hC.trans hsub) hC' u hu ((huj.mono hsub).trans hjoin.symm)
        · exact hR1 r' hr' C (hC.trans hsub) hC' u hu (huj.mono hsub))
      (by
        have aux : ∀ r' ∈ R, ¬ G.Joined (I \ {e}) s r' := fun r' hr' h => by
          have : r = r' := hR2 r hr r' hr' (hjoin.trans (h.mono hsub))
          exact hnot (this ▸ h.symm)
        rintro a (rfl | ha) b (rfl | hb) hab
        · rfl
        · exact absurd hab (aux b hb)
        · exact absurd hab.symm (aux a ha)
        · exact hR2 a ha b hb (hab.mono hsub))
    obtain ⟨h4, h5⟩ := extend e he s (by simp [hs]) φ h1 h2 (fun g hg h => h3 g hg (Or.inl h))
    refine ⟨_, h4, h5, fun g hg => ?_⟩
    by_cases hge : g = e
    · subst hge; simpa using hsR
    · rw [Function.update_of_ne hge]; exact fun h => h3 g ⟨hg, hge⟩ (Or.inr h)
  intro R hR1 hR2
  by_cases hR : ∃ r ∈ R, ∃ e ∈ I, r ∈ G.ends e
  · exact case1 R hR1 hR2 hR
  -- second case: no edge touches a root, so every choice avoids `R`
  suffices h : ∃ φ : E → V, (∀ e ∈ I, φ e ∈ G.ends e) ∧ Set.InjOn φ I by
    obtain ⟨φ, h1, h2⟩ := h
    exact ⟨φ, h1, h2, fun e he h => hR ⟨_, h, e, he, h1 e he⟩⟩
  by_cases hC : ∃ C ⊆ I, G.IsCycle C
  · obtain ⟨C, hCI, hC⟩ := hC
    have : ∃ e, e ∈ C := by obtain ⟨n, v, e, -, -, -, rfl⟩ := hC; exact ⟨e 0, Set.mem_range_self 0⟩
    obtain ⟨e, heC⟩ := this
    have he := hCI heC
    have hre : (G.ends e).out.1 ∈ G.ends e := Sym2.out_fst_mem _
    set r := (G.ends e).out.1
    obtain ⟨φ, h1, h2, h3⟩ := ih _ (hlt e he) (I \ {e}) rfl (hI.mono Set.sdiff_subset) {r}
      (by
        rintro _ rfl C' hC'I hC' u hu huj
        have := hI C' C (hC'I.trans Set.sdiff_subset) hCI hC' hC ⟨u, hu, r, ⟨e, heC, hre⟩, huj.mono Set.sdiff_subset⟩
        exact (hC'I (this ▸ heC)).2 rfl)
      (by rintro _ rfl _ rfl _; rfl)
    exact ⟨_, extend e he r hre φ h1 h2 (fun g hg h => h3 g hg h)⟩
  · by_cases hI0 : ∃ e, e ∈ I
    · obtain ⟨e, he⟩ := hI0
      obtain ⟨φ, h1, h2, -⟩ := case1 {(G.ends e).out.1} (fun _ _ C hCI hC' => absurd ⟨C, hCI, hC'⟩ hC)
        (by rintro _ rfl _ rfl _; rfl) ⟨_, rfl, e, he, Sym2.out_fst_mem _⟩
      exact ⟨φ, h1, h2⟩
    · exact ⟨fun e => (G.ends e).out.1, fun e he => absurd ⟨e, he⟩ hI0, fun e he => absurd ⟨e, he⟩ hI0⟩

/-- The encoding: at most one cycle in each component if and only if there is an injective choice of ends. -/
theorem bicircularIndep_iff [Finite E] {I : Set E} : G.BicircularIndep I ↔ G.HasChoice I := by
  refine ⟨fun h => ?_, HasChoice.bicircularIndep⟩
  obtain ⟨φ, h1, h2, -⟩ := exists_choice_avoiding _ I rfl h ∅ (by simp) (by simp)
  exact ⟨φ, h1, h2⟩

end Multigraph
