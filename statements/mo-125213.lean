import Mathlib

/-!
# Minimal prime ideals of a crossed product

Simone Virili asks whether finite subgroups control the minimal prime ideals of a crossed
product, and whether these ideals are induced from minimal primes of finite subgroup rings.
The coefficient ring is left Noetherian and the grading group is polycyclic-by-finite.
Source: https://mathoverflow.net/questions/125213/minimal-prime-ideals-of-a-group-ring
Credit: @Dcz000
-/

namespace OMA.S_mo_125213

universe u v w

/-- A subnormal series with cyclic factors, read from the whole group down to the identity. -/
def HasCyclicSeries : ℕ → (K : Type v) → [Group K] → Prop
  | 0, K, _ => Subsingleton K
  | n + 1, K, _ => ∃ H : Subgroup K, ∃ hH : H.Normal,
      letI := hH
      IsCyclic (K ⧸ H) ∧ HasCyclicSeries n H

def PolycyclicByFinite (G : Type v) [Group G] : Prop :=
  ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧ ∃ n : ℕ, HasCyclicSeries n H

/-- A normalized crossed product. Every element has a unique finite expansion in units
indexed by the group, with coefficients on the left. Conjugation preserves the coefficient
ring, and the product of two basis units differs from the unit of the product degree by a
unit in the coefficient ring. -/
structure CrossedProduct (R : Type u) (G : Type v) (A : Type w) [Ring R] [Group G] [Ring A] where
  coeff : R →+* A
  coeff_injective : Function.Injective coeff
  symbol : G → Aˣ
  symbol_one : symbol 1 = 1
  normalizes : ∀ g : G,
    Set.range (fun r : R => (symbol g : A) * coeff r * (↑((symbol g)⁻¹) : A)) = Set.range coeff
  multiplication : ∀ g h : G, ∃ t : Rˣ,
    (symbol g : A) * (symbol h : A) = coeff (t : R) * (symbol (g * h) : A)
  expansion : Function.Bijective (fun c : G →₀ R => c.sum fun g r => coeff r * (symbol g : A))

variable {R : Type u} {G : Type v} {A : Type w} [Ring R] [Group G] [Ring A]

/-- The subring usually written R*H. -/
def CrossedProduct.subgroupRing (C : CrossedProduct R G A) (H : Subgroup G) : Subring A :=
  Subring.closure (Set.range C.coeff ∪ Set.range (fun h : H => (C.symbol (h : G) : A)))

/-- The elementwise criterion for a prime two-sided ideal in a possibly noncommutative ring. -/
def IsPrimeIdeal {B : Type*} [Ring B] (P : TwoSidedIdeal B) : Prop :=
  P ≠ ⊤ ∧ ∀ a b : B, (∀ x : B, a * x * b ∈ P) → a ∈ P ∨ b ∈ P

def IsMinimalPrime {B : Type*} [Ring B] (P : TwoSidedIdeal B) : Prop :=
  IsPrimeIdeal P ∧ ∀ Q : TwoSidedIdeal B, IsPrimeIdeal Q → Q ≤ P → P ≤ Q

/-- The left ideal generated in the whole crossed product by the contraction of P to R*H. -/
def FiniteControl (C : CrossedProduct R G A) : Prop :=
  ∀ P : TwoSidedIdeal A, IsMinimalPrime P → ∃ H : Subgroup G, Finite H ∧
    (Submodule.span A ((P : Set A) ∩ (C.subgroupRing H : Set A)) : Set A) = (P : Set A)

/-- The stronger induction property uses a minimal two-sided prime of the subgroup ring. -/
def FiniteInduction (C : CrossedProduct R G A) : Prop :=
  ∀ P : TwoSidedIdeal A, IsMinimalPrime P → ∃ H : Subgroup G, Finite H ∧
    ∃ Q : TwoSidedIdeal (C.subgroupRing H), IsMinimalPrime Q ∧
      (Submodule.span A (Subtype.val '' (Q : Set (C.subgroupRing H))) : Set A) = (P : Set A)

theorem main :
    ∀ (R : Type u) [Ring R] [IsNoetherianRing R] (G : Type v) [Group G]
      (A : Type w) [Ring A] (C : CrossedProduct R G A),
      PolycyclicByFinite G → FiniteControl C ∧ (FiniteControl C → FiniteInduction C) := by
  sorry

end OMA.S_mo_125213
