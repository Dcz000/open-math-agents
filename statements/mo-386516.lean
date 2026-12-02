import Mathlib

/-!
# A rigid inclusion between two nonrigid atomless complete Boolean algebras

Doug McLellan asks whether the pointwise stabilizer of a proper complete Boolean
subalgebra can be trivial when both the subalgebra and the ambient algebra are
nonrigid and atomless.
Source: https://mathoverflow.net/questions/386516/rigid-boolean-inclusions
Credit: @Dcz000
-/

namespace OMA.S_mo_386516

/-- Order automorphisms of a Boolean algebra preserve all of its Boolean operations. -/
def nonrigid (A : Type*) [BooleanAlgebra A] : Prop :=
  ∃ σ : A ≃o A, ∃ a : A, σ a ≠ a

/-- An injective complete lattice homomorphism realizes its image as a complete
Boolean subalgebra. Failure of surjectivity means the inclusion is proper. -/
def hasRigidInclusion (A B : Type*) [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B] : Prop :=
  (∀ a : A, ¬ IsAtom a) ∧ (∀ b : B, ¬ IsAtom b) ∧ nonrigid A ∧ nonrigid B ∧
  ∃ ι : CompleteLatticeHom A B, Function.Injective ι ∧ ¬ Function.Surjective ι ∧
    ∀ σ : B ≃o B, (∀ a : A, σ (ι a) = ι a) → ∀ b : B, σ b = b

theorem main :
    ∃ (A B : Type) (a : CompleteBooleanAlgebra A) (b : CompleteBooleanAlgebra B),
      @hasRigidInclusion A B a b := by
  sorry

end OMA.S_mo_386516
