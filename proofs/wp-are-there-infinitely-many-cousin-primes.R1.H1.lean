import OMAReductions.R_wp_are_there_infinitely_many_cousin_primes_R1

-- Proof of wp-are-there-infinitely-many-cousin-primes.R1.H1
-- Credit: @Oceanswave

open OMA.S_wp_are_there_infinitely_many_cousin_primes (IsCousinPrime)

private lemma prime_of_sieve {m : ℕ} (hm : 2 ≤ m) (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m)
    (hdiv : ∀ q : ℕ, q.Prime → 5 ≤ q → q ^ 2 ≤ m → ¬ q ∣ m) : m.Prime := by
  by_contra hnp
  let q : ℕ := m.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ m := Nat.minFac_dvd m
  have hqsq : q ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hq2 : 2 ≤ q := hqp.two_le
  have hq_ne2 : q ≠ 2 := fun h => h2 (h ▸ hqd)
  have hq_ne3 : q ≠ 3 := fun h => h3 (h ▸ hqd)
  have hq_ne4 : q ≠ 4 := fun h => absurd (h ▸ hqp) (by decide)
  exact hdiv q hqp (by omega) hqsq hqd

theorem OMA.solution : OMA.R_wp_are_there_infinitely_many_cousin_primes_R1.H1 := by
  intro hsieve
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k, hk, hq⟩ := hsieve N
  refine ⟨6 * k + 1, ?_, by omega⟩
  refine ⟨?_, ?_⟩
  · exact prime_of_sieve (by omega)
      (fun ⟨t, ht⟩ => by omega)
      (fun ⟨t, ht⟩ => by omega)
      (fun q hqp hq5 hqsq => (hq q hqp hq5 (by omega)).1)
  · rw [show 6 * k + 1 + 4 = 6 * k + 5 by omega]
    exact prime_of_sieve (by omega)
      (fun ⟨t, ht⟩ => by omega)
      (fun ⟨t, ht⟩ => by omega)
      (fun q hqp hq5 hqsq => (hq q hqp hq5 hqsq).2)
