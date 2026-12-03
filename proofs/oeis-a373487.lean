import OMAStatements.S_oeis_a373487

open OMA.S_oeis_a373487

namespace OMA.A373487Short

/-- Karttunen's counterexample, with primorial digits 1 at 67 and 2 at 113. -/
private def witness : ℕ := 559469993635709872356669612125495026320977730

-- Above 113 each digit has a place value larger than the entire witness.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem exp_witness : primorialExp witness = 855523 := by
  unfold primorialExp
  rw [← Finset.prod_subset (s₁ := (Finset.range 114).filter Nat.Prime)]
  · decide
  · apply Finset.filter_subset_filter
    apply Finset.range_mono
    decide
  · intro p hp hsmall
    have hprime := (Finset.mem_filter.mp hp).2
    have hle : 114 ≤ p := by
      by_contra! h
      exact hsmall (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hprime⟩)
    have hbound : witness < primorial (p - 1) :=
      lt_of_lt_of_le (show witness < primorial 113 by decide) (primorial_mono (by omega))
    simp [digit, Nat.div_eq_of_lt hbound]

private theorem derivative_value : arithDeriv 855523 = 27911 := by
  have hp : Nat.Prime 113 := by norm_num
  have hq : Nat.Prime 67 := by norm_num
  rw [arithDeriv, show (855523 : ℕ) = 113 ^ 2 * 67 by decide,
    Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_pow _ (by decide),
    hp.primeFactors, hq.primeFactors, Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_pow, hp.factorization, hq.factorization]
  norm_num [Finset.sum_insert]

end OMA.A373487Short

open OMA.A373487Short

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373487.main) := by
  intro h
  have divides : a327860 witness ∣ witness := by
    rw [a327860, exp_witness, derivative_value]
    decide
  have small := h witness divides 113 (by norm_num)
  have hd : digit 113 witness = 2 := by decide
  omega
