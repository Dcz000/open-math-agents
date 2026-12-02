import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R1

/-!
# Wieferich primes for powers of a base

Every Wieferich prime for a base `b` also works for `b ^ d`. Descent on the base reduces
the counting conjecture to prime bases and composite bases that are not proper powers.
The conventions at bases zero and one give all ordinary primes in both cases.
-/

-- Credit: @Dcz000
namespace OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1

/-- Infinitude for bases consisting of a single prime. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → {p : ℕ | IsWieferichPrimeBase q p}.Infinite

/-- Infinitude for composite bases that are not powers of smaller bases. -/
def H2 : Prop := ∀ a : ℕ, 1 < a → ¬ a.Prime →
    (∀ b d : ℕ, 1 < b → 1 < d → a ≠ b ^ d) →
    {p : ℕ | IsWieferichPrimeBase a p}.Infinite

/-- Raising a fixed base to any natural power preserves each Wieferich prime individually. -/
lemma raise_base {a p : ℕ} (hp : IsWieferichPrimeBase a p) (d : ℕ) :
    IsWieferichPrimeBase (a ^ d) p := by
  by_cases ha : a = 0
  · subst a
    cases d <;> simpa using hp.prime
  · apply IsWieferichPrimeBase.of_pow_modEq hp.prime
    calc
      (a ^ d) ^ (p - 1) = (a ^ (p - 1)) ^ d := by rw [← pow_mul, ← pow_mul, Nat.mul_comm d]
      _ ≡ 1 [MOD p ^ 2] := by simpa only [one_pow] using (hp.pow_modEq ha).pow d

theorem main : H1 → H2 → OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1.H2 := by
  intro primes composites
  have all_bases (a : ℕ) : {p : ℕ | IsWieferichPrimeBase a p}.Infinite := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      by_cases ha : 1 < a
      · by_cases hprime : a.Prime
        · exact primes a hprime
        by_cases power : ∃ b d : ℕ, 1 < b ∧ 1 < d ∧ a = b ^ d
        · obtain ⟨b, d, hb, hd, rfl⟩ := power
          exact (ih b (lt_self_pow₀ hb hd)).mono (fun _ hp => raise_base hp d)
        · apply composites a ha hprime
          intro b d hb hd eq
          exact power ⟨b, d, hb, hd, eq⟩
      · have hsmall : a = 0 ∨ a = 1 := by omega
        rcases hsmall with rfl | rfl <;> simpa using Nat.infinite_setOfPred_prime
  intro a m
  obtain ⟨s, hs, hfin, hcard⟩ := (all_bases a).exists_subset_ncard_eq m
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨B + 1, ?_⟩
  rw [← hcard]
  exact Set.ncard_le_ncard (fun p hp => ⟨hs hp, Nat.lt_succ_of_le (hB hp)⟩)
    ((Set.finite_lt_nat (B + 1)).subset Set.inter_subset_right)

end OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1_H2_R1
