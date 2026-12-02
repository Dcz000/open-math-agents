import Mathlib

/-!
# First Tor for a finitely generated submodule of a division ring

George Hayduke asks for a concrete example of an embedded ring R in a division ring D
and a finitely generated left R-submodule M of D for which Tor₁ᴿ(D, M) is nonzero.
Here D is a right R-module in the tensor product and a left R-module when forming M.
Source: https://mathoverflow.net/questions/475352/mathrmtors-for-submodules-of-division-rings
Credit: @Dcz000
-/

namespace OMA.S_mo_475352

open scoped TensorProduct

/-- Quotienting the tensor product of abelian groups by these relations gives D ⊗_R V.
The ring homomorphism need not have central image. -/
def balancingRelations {R D : Type*} [Ring R] [DivisionRing D] (ι : R →+* D)
    (V : Type*) [AddCommGroup V] [Module R V] : Submodule ℤ (D ⊗[ℤ] V) :=
  Submodule.span ℤ {z | ∃ (d : D) (r : R) (v : V),
    z = ((d * ι r) ⊗ₜ[ℤ] v) - (d ⊗ₜ[ℤ] (r • v))}

/-- A nonzero class in the kernel of the map D ⊗_R V → D ⊗_R W induced by f. -/
def hasTensorKernel {R D V W : Type*} [Ring R] [DivisionRing D]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (ι : R →+* D) (f : V →ₗ[R] W) : Prop :=
  ∃ z : D ⊗[ℤ] V, z ∉ balancingRelations ι V ∧
    TensorProduct.map (LinearMap.id : D →ₗ[ℤ] D) f.toAddMonoidHom.toIntLinearMap z ∈
      balancingRelations ι W

/-- For a finite free cover p : F → M with kernel K, the Tor exact sequence identifies
Tor₁ᴿ(D, M) with the kernel of D ⊗_R K → D ⊗_R F. -/
def hasExample (R D : Type*) [Ring R] [DivisionRing D] : Prop :=
  ∃ ι : R →+* D, Function.Injective ι ∧
    letI : Module R D := ι.toModule
    ∃ M : Submodule R D, M.FG ∧
      ∃ (n : ℕ) (p : (Fin n → R) →ₗ[R] M), Function.Surjective p ∧
        hasTensorKernel ι (LinearMap.ker p).subtype

theorem main :
    ∃ (R D : Type) (r : Ring R) (d : DivisionRing D), @hasExample R D r d := by
  sorry

end OMA.S_mo_475352
