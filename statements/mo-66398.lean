import Mathlib

/-!
# A weakly Lindelöf determined Banach space without a copy of c₀

Robb Fry asks for a weakly Lindelöf determined Banach space that contains no
isomorphic copy of c₀ and fails to be weak Asplund. We use real scalars and the
weak-star Corson compact characterization of weakly Lindelöf determined spaces.
The characterization and the definition of weak Asplundness are given in
Argyros and Mercourakis, *On weakly Lindelöf Banach spaces*, §1 and preliminaries.
Source: https://mathoverflow.net/questions/66398/wld-banach-spaces
Credit: @Dcz000
-/

namespace OMA.S_mo_66398

open scoped ZeroAtInfty

variable (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The operator-norm unit ball with the subspace topology from the weak-star dual. -/
abbrev weakStarUnitBall := {f : WeakDual ℝ X // ‖f.toStrongDual‖ ≤ 1}

/-- A Corson compact admits an embedding into a product of real lines whose
image points all have countable support. -/
def weaklyLindelofDetermined : Prop :=
  ∃ (Γ : Type) (e : weakStarUnitBall X → Γ → ℝ), Topology.IsEmbedding e ∧
    ∀ f, (Function.support (e f)).Countable

/-- On the discrete natural numbers, continuous functions vanishing at infinity
are the null sequences with their supremum norm. A bounded-below operator
identifies this Banach space with a closed linear subspace of X. -/
def containsCopyOfC0 : Prop :=
  ∃ (T : C₀(ℕ, ℝ) →L[ℝ] X) (c : ℝ), 0 < c ∧ ∀ z, c * ‖z‖ ≤ ‖T z‖

/-- Each continuous convex function on a nonempty open convex set is Gâteaux
differentiable on a dense G-delta subset of that set. -/
def weakAsplund : Prop :=
  ∀ (U : Set X) (f : X → ℝ), U.Nonempty → IsOpen U → ConvexOn ℝ U f →
    ContinuousOn f U → ∃ D : Set U, Dense D ∧ IsGδ D ∧
      ∀ x ∈ D, ∃ L : X →L[ℝ] ℝ, ∀ v : X,
        HasDerivAt (fun t : ℝ => f ((x : X) + t • v)) (L v) 0

theorem main :
    ∃ (X : Type) (g : NormedAddCommGroup X),
      letI := g
      ∃ s : NormedSpace ℝ X,
        letI := s
        CompleteSpace X ∧ weaklyLindelofDetermined X ∧ ¬ containsCopyOfC0 X ∧ ¬ weakAsplund X := by
  sorry

end OMA.S_mo_66398
