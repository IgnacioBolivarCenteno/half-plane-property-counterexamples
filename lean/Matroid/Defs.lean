import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Definitions: bicircular matroids, positroids, the Rayleigh and the half-plane property

Everything here is a definition in the sense of the sources
(A. K. Tewari, arXiv 2402.06302 and 2309.17091; Choe, Oxley, Sokal, Wagner, math/0202034).
A matroid `M` on a finite type `E` is Mathlib's `Matroid E`; `M.IsBase B` says that the set `B` is a basis,
`M.Indep I` that `I` is independent, and `M.E` is the ground set.
-/

open Finset MvPolynomial

/-- A multigraph with vertices `V` and edges `E`: the edge `e` joins the two vertices of the unordered pair
`ends e`. The pair may be `s(v, v)`, which is a loop at `v`, and different edges may have the same ends. -/
structure Multigraph (V E : Type*) where
  /-- the two ends of an edge -/
  ends : E → Sym2 V

namespace Multigraph

variable {V E : Type*} (G : Multigraph V E)

/-- The vertices touched by a set `C` of edges. -/
def verts (C : Set E) : Set V := {u | ∃ e ∈ C, u ∈ G.ends e}

/-- The simple graph on all the vertices in which `u ≠ v` are adjacent when some edge of `I` joins them. It is used
only to say when two vertices are in the same connected component of the graph `(V, I)`. -/
def skeleton (I : Set E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ I, G.ends e = s(u, v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ he => ⟨he.1, he.2.trans Sym2.eq_swap⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `u` and `w` are in the same connected component of the graph `(V, I)`. -/
def Joined (I : Set E) (u w : V) : Prop := (G.skeleton I).Reachable u w

/-- `C` is the edge set of a cycle: there are distinct vertices `v 0, ..., v n` and distinct edges `e 0, ..., e n`
such that `e i` joins `v i` and `v (i+1)`, indices modulo `n+1`, and `C = {e 0, ..., e n}`.
A loop is a cycle (`n = 0`) and two parallel edges are a cycle (`n = 1`). -/
def IsCycle (C : Set E) : Prop :=
  ∃ (n : ℕ) (v : Fin (n + 1) → V) (e : Fin (n + 1) → E), Function.Injective v ∧ Function.Injective e ∧
    (∀ i, G.ends (e i) = s(v i, v (i + 1))) ∧ C = Set.range e

/-- `I` is independent in the bicircular matroid of `G`: every connected component of `(V, I)` contains at most one
cycle. In other words, two cycles of `I` in the same component are equal. -/
def BicircularIndep (I : Set E) : Prop :=
  ∀ C C' : Set E, C ⊆ I → C' ⊆ I → G.IsCycle C → G.IsCycle C' →
    (∃ u ∈ G.verts C, ∃ w ∈ G.verts C', G.Joined I u w) → C = C'

/-- `B` is a spanning unicyclic edge set: every connected component of `(V, B)` contains exactly one cycle. (Every
vertex `w` lies in some component; the condition says that this component contains exactly one cycle.) -/
def SpanningUnicyclic (B : Set E) : Prop :=
  ∀ w : V, ∃! C : Set E, C ⊆ B ∧ G.IsCycle C ∧ ∃ u ∈ G.verts C, G.Joined B w u

end Multigraph

namespace Matroid

variable {E : Type*}

/-- `M` is the bicircular matroid of the multigraph `G`: the ground set is the set of all edges and the independent
sets are the edge sets in which every component has at most one cycle. -/
structure IsBicircularOf {V : Type*} (M : Matroid E) (G : Multigraph V E) : Prop where
  ground : M.E = Set.univ
  indep_iff : ∀ I : Set E, M.Indep I ↔ G.BicircularIndep I

/-- `M` is a bicircular matroid: the bicircular matroid of some multigraph with finitely many vertices. -/
def IsBicircular (M : Matroid E) : Prop :=
  ∃ (V : Type) (_ : Finite V) (G : Multigraph V E), M.IsBicircularOf G

/-- `M` is the matroid of the columns of the real `k × n` matrix `A`: the bases are the sets of `k` columns with
nonzero minor. (A matroid has a basis, so this includes that `A` has rank `k`.) The set of columns is given by an
increasing map `s : Fin k ↪o Fin n`. -/
structure IsColumnMatroidOf {k n : ℕ} (M : Matroid (Fin n)) (A : Matrix (Fin k) (Fin n) ℝ) : Prop where
  ground : M.E = Set.univ
  isBase_iff : ∀ B : Set (Fin n), M.IsBase B ↔ ∃ s : Fin k ↪o Fin n, B = Set.range s ∧ (A.submatrix id s).det ≠ 0

/-- `M` is a positroid of rank `k` (for the usual order of `0, ..., n-1`): the matroid of the columns of a real
`k × n` matrix whose `k × k` minors, with the columns in increasing order, are all nonnegative. -/
def IsPositroidOfRank {n : ℕ} (M : Matroid (Fin n)) (k : ℕ) : Prop :=
  ∃ A : Matrix (Fin k) (Fin n) ℝ, (∀ s : Fin k ↪o Fin n, 0 ≤ (A.submatrix id s).det) ∧ M.IsColumnMatroidOf A

variable [Fintype E]

open Classical in
/-- The basis generating polynomial: the sum over the bases `B` of the product of the variables `X i`, `i ∈ B`. -/
noncomputable def basisPoly (R : Type*) [CommSemiring R] (M : Matroid E) : MvPolynomial E R :=
  ∑ B ∈ univ.filter (fun B : Finset E => M.IsBase (B : Set E)), ∏ i ∈ B, X i

/-- The Rayleigh property: `∂ᵢf(x) ∂ⱼf(x) ≥ ∂ᵢ∂ⱼf(x) f(x)` for the basis generating polynomial `f`, all positive
weights `x` and all `i`, `j`. (For `i = j` this says nothing, since then `∂ᵢ∂ᵢf = 0`.) -/
def IsRayleigh (M : Matroid E) : Prop :=
  ∀ x : E → ℝ, (∀ i, 0 < x i) → ∀ i j : E,
    eval x (pderiv i (pderiv j (M.basisPoly ℝ))) * eval x (M.basisPoly ℝ) ≤
      eval x (pderiv i (M.basisPoly ℝ)) * eval x (pderiv j (M.basisPoly ℝ))

/-- The strong Rayleigh property: the same inequality for all real `x`. -/
def IsStronglyRayleigh (M : Matroid E) : Prop :=
  ∀ x : E → ℝ, ∀ i j : E,
    eval x (pderiv i (pderiv j (M.basisPoly ℝ))) * eval x (M.basisPoly ℝ) ≤
      eval x (pderiv i (M.basisPoly ℝ)) * eval x (pderiv j (M.basisPoly ℝ))

/-- The half-plane property: the basis generating polynomial has no zero in which all the variables have positive
imaginary part. (The polynomial is homogeneous, so any other open half-plane bounded by a line through `0` gives the
same property.) -/
def HasHalfPlaneProperty (M : Matroid E) : Prop :=
  ∀ z : E → ℂ, (∀ i, 0 < (z i).im) → eval z (M.basisPoly ℂ) ≠ 0

end Matroid

/-! ## Sanity checks of the definitions -/

namespace Multigraph

/-- One vertex, two loops. -/
private def twoLoops : Multigraph (Fin 1) (Fin 2) := ⟨fun _ => s(0, 0)⟩

/-- Two vertices, two parallel edges. -/
private def digon : Multigraph (Fin 2) (Fin 2) := ⟨fun _ => s(0, 1)⟩

/-- A loop is a cycle. -/
example : twoLoops.IsCycle {0} :=
  ⟨0, fun _ => 0, fun _ => 0, by decide, by decide, by decide, by simp⟩

/-- Two loops at the same vertex are not independent. -/
example : ¬ twoLoops.BicircularIndep {0, 1} := fun h => by
  have := h {0} {1} (by simp) (by simp)
    ⟨0, fun _ => 0, fun _ => 0, by decide, by decide, by decide, by simp⟩
    ⟨0, fun _ => 0, fun _ => 1, by decide, by decide, by decide, by simp⟩
    ⟨0, ⟨0, by simp, by simp [twoLoops]⟩, 0, ⟨1, by simp, by simp [twoLoops]⟩, SimpleGraph.Reachable.refl _⟩
  simp at this

/-- Two parallel edges are a cycle. -/
example : digon.IsCycle {0, 1} :=
  ⟨1, id, id, by decide, by decide, by decide, by ext x; fin_cases x <;> simp⟩

/-- One edge that is not a loop is not a cycle. -/
example : ¬ digon.IsCycle {0} := by
  rintro ⟨n, v, e, hv, he, h, hC⟩
  have h0 : ∀ i, e i = 0 := fun i => by
    have : e i ∈ ({0} : Set (Fin 2)) := hC ▸ Set.mem_range_self i
    simpa using this
  have h1 : (0 : Fin (n + 1)) + 1 = 0 := he ((h0 _).trans (h0 _).symm)
  have := h 0
  rw [h1] at this
  simp [digon] at this
  omega

end Multigraph
