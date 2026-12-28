import Matroid.Bicircular
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.FinRange

/-!
# Counting bases inside the Lean kernel

* `card_filter_powersetCard`: the number of `k`-element subsets of `Fin n` with a property is a count over the list of
  all sublists of length `k` of `[0, ..., n-1]`.
* `search`: a small backtracking search that decides whether a list of edges has an injective choice of ends;
  `search_iff` proves that it is correct.
-/

open Finset

theorem card_filter_powersetCard {n k : ℕ} (Q : Finset (Fin n) → Prop) [DecidablePred Q] (q : List (Fin n) → Bool)
    (h : ∀ (l : List (Fin n)) (B : Finset (Fin n)), l.Nodup → B.1 = ↑l → (Q B ↔ q l = true)) :
    ((powersetCard k univ).filter Q).card = (List.sublistsLen k (List.finRange n)).countP q := by
  classical
  let Q' : Multiset (Fin n) → Prop := fun m => ∃ hm : m.Nodup, Q ⟨m, hm⟩
  have h1 : ((powersetCard k (univ : Finset (Fin n))).filter Q).card =
      Multiset.countP Q' ((powersetCard k (univ : Finset (Fin n))).val.map Finset.val) := by
    rw [Multiset.countP_map, Finset.card_def, Finset.filter_val]
    congr 1
    refine Multiset.filter_congr fun B _ => ?_
    exact ⟨fun hB => ⟨B.2, hB⟩, fun ⟨_, hB⟩ => hB⟩
  rw [h1, Finset.map_val_val_powersetCard]
  have h2 : (univ : Finset (Fin n)).val = ↑(List.finRange n) := rfl
  rw [h2, Multiset.powersetCard_coe, Multiset.coe_countP, List.countP_map]
  refine List.countP_congr fun l hl => ?_
  have hnd : l.Nodup := (List.mem_sublistsLen.1 hl).1.nodup (List.nodup_finRange n)
  simp only [Function.comp_apply, decide_eq_true_eq, Q']
  exact ⟨fun ⟨hm, hq⟩ => (h l _ hnd rfl).1 hq, fun hq => ⟨by simpa using hnd, (h l _ hnd rfl).2 hq⟩⟩

variable {V E : Type*} [DecidableEq V]

/-- Backtracking: can the edges of the list choose one of their ends `a e`, `b e`, all different and outside `used`? -/
def search (a b : E → V) : List E → List V → Bool
  | [], _ => true
  | e :: l, used =>
    (!decide (a e ∈ used) && search a b l (a e :: used)) || (!decide (b e ∈ used) && search a b l (b e :: used))

theorem search_iff (a b : E → V) (d : E → V) : ∀ (l : List E) (used : List V), l.Nodup →
    (search a b l used = true ↔ ∃ φ : E → V, (∀ e ∈ l, φ e = a e ∨ φ e = b e) ∧ Set.InjOn φ {e | e ∈ l} ∧
      ∀ e ∈ l, φ e ∉ used) := by
  classical
  intro l
  induction l with
  | nil => intro used _; simp only [search, true_iff]; exact ⟨d, by simp, by simp, by simp⟩
  | cons e l ih =>
    intro used hnd
    obtain ⟨hel, hnd⟩ := List.nodup_cons.1 hnd
    have hne : ∀ g ∈ l, g ≠ e := fun g hg h => hel (h ▸ hg)
    simp only [search, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ih _ hnd]
    -- one branch of the search
    have branch : ∀ x, (x = a e ∨ x = b e) → x ∉ used →
        (∃ φ : E → V, (∀ e ∈ l, φ e = a e ∨ φ e = b e) ∧ Set.InjOn φ {e | e ∈ l} ∧ ∀ g ∈ l, φ g ∉ x :: used) →
        ∃ φ : E → V, (∀ g ∈ e :: l, φ g = a g ∨ φ g = b g) ∧ Set.InjOn φ {g | g ∈ e :: l} ∧
          ∀ g ∈ e :: l, φ g ∉ used := by
      rintro x hx hxu ⟨φ, h1, h2, h3⟩
      refine ⟨Function.update φ e x, ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · simpa using hx
        · rw [Function.update_of_ne (hne g hg)]; exact h1 g hg
      · intro g hg g' hg' h
        rcases List.mem_cons.1 hg with rfl | hl <;> rcases List.mem_cons.1 hg' with rfl | hl'
        · rfl
        · rw [Function.update_self, Function.update_of_ne (hne g' hl')] at h
          exact absurd (h ▸ List.mem_cons_self) (h3 g' hl')
        · rw [Function.update_self, Function.update_of_ne (hne g hl)] at h
          exact absurd (h ▸ List.mem_cons_self) (h3 g hl)
        · rw [Function.update_of_ne (hne g hl), Function.update_of_ne (hne g' hl')] at h
          exact h2 hl hl' h
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · simpa using hxu
        · rw [Function.update_of_ne (hne g hg)]; exact fun h => h3 g hg (List.mem_cons_of_mem _ h)
    constructor
    · rintro (⟨h, hφ⟩ | ⟨h, hφ⟩)
      · exact branch _ (Or.inl rfl) h hφ
      · exact branch _ (Or.inr rfl) h hφ
    · rintro ⟨φ, h1, h2, h3⟩
      have hrest : ∃ φ' : E → V, (∀ g ∈ l, φ' g = a g ∨ φ' g = b g) ∧ Set.InjOn φ' {g | g ∈ l} ∧
          ∀ g ∈ l, φ' g ∉ φ e :: used := by
        refine ⟨φ, fun g hg => h1 g (List.mem_cons_of_mem _ hg), h2.mono fun g hg => List.mem_cons_of_mem _ hg, ?_⟩
        intro g hg h
        rcases List.mem_cons.1 h with h | h
        · exact hne g hg (h2 (List.mem_cons_of_mem _ hg) List.mem_cons_self h)
        · exact h3 g (List.mem_cons_of_mem _ hg) h
      have hu := h3 e List.mem_cons_self
      rcases h1 e List.mem_cons_self with h | h
      · exact Or.inl ⟨h ▸ hu, h ▸ hrest⟩
      · exact Or.inr ⟨h ▸ hu, h ▸ hrest⟩

/-- The search decides the encoding of independence. -/
theorem Multigraph.hasChoice_iff_search (G : Multigraph V E) (a b : E → V) (hG : ∀ e, G.ends e = s(a e, b e))
    (l : List E) (hl : l.Nodup) : G.HasChoice {e | e ∈ l} ↔ search a b l [] = true := by
  rw [search_iff a b a l [] hl]
  refine exists_congr fun φ => ⟨fun ⟨h1, h2⟩ => ⟨fun e he => ?_, h2, by simp⟩, fun ⟨h1, h2, _⟩ => ⟨fun e he => ?_, h2⟩⟩
  · have := h1 e he; rwa [hG, Sym2.mem_iff] at this
  · rw [hG, Sym2.mem_iff]; exact h1 e he
