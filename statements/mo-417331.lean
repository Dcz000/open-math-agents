import Mathlib

/-!
# Inverse kernel for a Fredholm equation on the unit interval

For a real H¹ kernel k on the unit square, suppose that I + K is invertible on L².
The question asks whether its inverse is I + L for one integral kernel l of the same
Sobolev regularity. The integrals and equalities below use Lebesgue measure.
Source: https://mathoverflow.net/questions/417331/structure-of-the-inverse-of-a-fredholm-integral-operator-of-the-second-kind
Credit: @Dcz000
-/

namespace OMA.S_mo_417331

open MeasureTheory Set

noncomputable def intervalVolume : Measure ℝ := volume.restrict (Icc 0 1)

noncomputable def squareVolume : Measure (ℝ × ℝ) := intervalVolume.prod intervalVolume

def openSquare : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, isOpen_Ioo.prod isOpen_Ioo⟩

/-- The kernel and both first weak partial derivatives are square integrable.
Tests have compact support in the open square, so no boundary condition is imposed. -/
def isH1 (k : ℝ × ℝ → ℝ) : Prop :=
  MemLp k 2 squareVolume ∧ ∃ dx dy : ℝ × ℝ → ℝ,
    MemLp dx 2 squareVolume ∧ MemLp dy 2 squareVolume ∧
    ∀ ψ : TestFunction openSquare ℝ ⊤,
      (∫ p, k p * (fderiv ℝ (fun z => ψ z) p) (1, 0) ∂squareVolume) =
        -(∫ p, dx p * ψ p ∂squareVolume) ∧
      (∫ p, k p * (fderiv ℝ (fun z => ψ z) p) (0, 1) ∂squareVolume) =
        -(∫ p, dy p * ψ p ∂squareVolume)

noncomputable def applyKernel (k : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, k (x, y) * u y ∂intervalVolume

def solves (k : ℝ × ℝ → ℝ) (u f : ℝ → ℝ) : Prop :=
  (fun x => u x + applyKernel k u x) =ᵐ[intervalVolume] f

/-- Invertibility on L², written using representatives modulo almost-everywhere equality. -/
def uniquelySolvable (k : ℝ × ℝ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, MemLp f 2 intervalVolume → ∃ u : ℝ → ℝ,
    MemLp u 2 intervalVolume ∧ solves k u f ∧
    ∀ v : ℝ → ℝ, MemLp v 2 intervalVolume → solves k v f → v =ᵐ[intervalVolume] u

theorem main :
    ∀ k : ℝ × ℝ → ℝ, isH1 k → uniquelySolvable k →
      ∃ l : ℝ × ℝ → ℝ, isH1 l ∧ ∀ f u : ℝ → ℝ,
        MemLp f 2 intervalVolume → MemLp u 2 intervalVolume → solves k u f →
        u =ᵐ[intervalVolume] (fun x => f x + applyKernel l f x) := by
  sorry

end OMA.S_mo_417331
