import Mathlib

/-!
# Hilbert compression of the iterated lamplighter group

The MathOverflow question asks for the Hilbert compression exponent of
C₂ ≀ (C₂ ≀ ℤ) and proposes the value 1/2. Both wreath products are restricted.
Naor and Peres, *Lₚ compression, traveling salesmen, and stable walks*, §1
and Question 10.6, give the compression convention and discuss this group.
Source: https://mathoverflow.net/questions/326493/hilbert-space-compression-of-lamplighter-over-lamplighter-groups
Credit: @Dcz000
-/

namespace OMA.S_mo_326493

open scoped lp symmDiff

/-- The Cayley graph of ℤ for the generators ±1. -/
def integerLine : SimpleGraph ℤ :=
  SimpleGraph.fromRel fun i j => j = i + 1

/-- A state records the finite set of lit C₂ lamps and the cursor position.
One step moves the cursor along an edge or toggles the lamp at its current position. -/
def lampGraph {V : Type*} [DecidableEq V] (base : SimpleGraph V) :
    SimpleGraph (Finset V × V) :=
  SimpleGraph.fromRel fun x y =>
    (x.1 = y.1 ∧ base.Adj x.2 y.2) ∨ (x.2 = y.2 ∧ y.1 = x.1 ∆ {x.2})

abbrev InnerState := Finset ℤ × ℤ
abbrev OuterState := Finset InnerState × InnerState

/-- The word metric is the shortest-path distance in this Cayley graph. -/
def iteratedGraph : SimpleGraph OuterState := lampGraph (lampGraph integerLine)

/-- An exponent is attained when a Lipschitz map has the indicated power-law
lower bound. The group is countable, so the closed span of any Hilbert-space
image is separable and the target may be taken to be real ℓ²(ℕ). -/
def compressionExponents : Set ℝ :=
  {α | 0 ≤ α ∧
    ∃ (f : OuterState → ℓ²(ℕ, ℝ)) (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ x y : OuterState, x ≠ y →
        let d : ℝ := iteratedGraph.dist x y
        c * d ^ α ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ C * d}

theorem main : sSup compressionExponents = (1 / 2 : ℝ) := by
  sorry

end OMA.S_mo_326493
