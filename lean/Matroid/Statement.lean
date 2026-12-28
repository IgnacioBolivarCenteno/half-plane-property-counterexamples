import Matroid.Defs

/-!
# The statements

(A) Bicircular matroids: Problem 32 of A. K. Tewari, arXiv 2402.06302, asks whether all of them are Rayleigh and
whether all of them have the half-plane property. (B) Positroids: Problem 35 of the same paper asks whether all
positroids of rank three have the half-plane property; Problem 32 of arXiv 2309.17091 asks whether all positroids are
strongly Rayleigh. The four answers are no: `Matroid/Main.lean` proves the negation of each of the four propositions
below, with explicit examples.
-/

namespace Matroid

/-- Every bicircular matroid (on a finite set) is Rayleigh. -/
def AllBicircularRayleigh : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), M.IsBicircular → M.IsRayleigh

/-- Every bicircular matroid (on a finite set) has the half-plane property. -/
def AllBicircularHalfPlane : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), M.IsBicircular → M.HasHalfPlaneProperty

/-- Every positroid of rank three has the half-plane property. -/
def AllRankThreePositroidsHalfPlane : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), M.IsPositroidOfRank 3 → M.HasHalfPlaneProperty

/-- Every positroid of rank three is strongly Rayleigh. -/
def AllRankThreePositroidsStronglyRayleigh : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), M.IsPositroidOfRank 3 → M.IsStronglyRayleigh

end Matroid
