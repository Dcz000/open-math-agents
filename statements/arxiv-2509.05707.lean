import Mathlib

/-!
# Rigidity for compact hyperbolic complex manifolds

Mu-Lin Li, Sheng Rao and Mengjiao Wang, *Rigidity for compact hyperbolic complex
manifolds*, Conjecture 1.4 in the setting of Corollary 1.3.
Source: https://arxiv.org/pdf/2509.05707#page=3
Credit: @Dcz000
-/

namespace OMA.S_arxiv_2509_05707

open scoped Manifold

/-- Among compact connected Riemann surfaces, those of genus zero are biholomorphic to
P¹ and those of genus one are complex elliptic curves. Their underlying surfaces are,
respectively, the one-point compactification of the complex plane and the two-torus. -/
def sphereOrEllipticBase (Y : Type*) [TopologicalSpace Y] : Prop :=
  Nonempty (Y ≃ₜ OnePoint ℂ) ∨ Nonempty (Y ≃ₜ (Circle × Circle))

/-- For compact complex manifolds this is Brody's characterization of Kobayashi
hyperbolicity, given in Section 2.1 of the source. -/
def entireCurvesConstant (m : ℕ) (H : Type*) [TopologicalSpace H]
    [ChartedSpace (Fin m → ℂ) H] : Prop :=
  ∀ f : ℂ → H, ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) ⊤ f → ∀ z : ℂ, f z = f 0

/-- A biholomorphism of H with a smooth fiber is equivalently a holomorphic embedding
in the total space with that fiber as its image. The immersion charts give the induced
complex submanifold structure. -/
def fiberLocus (m n : ℕ) (H X Y : Type*)
    [TopologicalSpace H] [ChartedSpace (Fin m → ℂ) H]
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] (π : X → Y) : Set Y :=
  {t | ∃ e : H → X, Topology.IsEmbedding e ∧
    (∀ h : H, Manifold.IsImmersionAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) ⊤ e h) ∧
    Set.range e = π ⁻¹' {t}}

theorem main :
    ∀ (m n : ℕ) (H X Y : Type*)
      [TopologicalSpace H] [T2Space H] [SecondCountableTopology H] [CompactSpace H]
      [ChartedSpace (Fin m → ℂ) H] [IsManifold 𝓘(ℂ, Fin m → ℂ) ⊤ H]
      [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ⊤ X]
      [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y]
      [ConnectedSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ⊤ Y] (π : X → Y),
      sphereOrEllipticBase Y → entireCurvesConstant m H → Function.Surjective π →
      IsProperMap π → (∀ x : X, Manifold.IsSubmersionAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ⊤ π x) →
      fiberLocus m n H X Y π = ∅ ∨ fiberLocus m n H X Y π = Set.univ := by
  sorry

end OMA.S_arxiv_2509_05707
