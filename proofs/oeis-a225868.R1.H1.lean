import OMAReductions.R_oeis_a225868_R1

/-!
# At most four divisors at the shift two

For an odd prime `m` in the sequence, every nontrivial divisor of `m+2` is
counted at `k=2`. If two distinct primes divide `m+2`, their product and `1`
complete the divisor set. For a prime power, the divisor bound gives the exponent.
The classification is due to Vladimir Shevelev. Project note 584422 records an
earlier formal verification by @diptobiswas. This file supplies an independent proof.
-/

-- Credit: @Dcz000
namespace OMA.ChenDivisors

open OMA.S_oeis_a225868

private theorem classify {n : ℕ} (hn : 1 < n) (hcard : n.divisors.card ≤ 4) :
    n.Prime ∨ n.primeFactorsList.length = 2 ∨ ∃ p : ℕ, p.Prime ∧ n = p ^ 3 := by
  classical
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd _
  by_cases hall : ∀ d : ℕ, d.Prime → d ∣ n → d = p
  · let k := n.primeFactorsList.length
    have hpower : n = p ^ k := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun h hd => hall _ h hd)
    have hk : k + 1 ≤ 4 := by
      have h := hcard
      rw [hpower, Nat.divisors_prime_pow hp] at h
      simpa using h
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with h | h | h | h
    · have : n = 1 := by simpa [h] using hpower
      omega
    · have he : n = p := by simpa [h] using hpower
      exact Or.inl (he ▸ hp)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨p, hp, by simpa [h] using hpower⟩)
  · push Not at hall
    obtain ⟨q, hq, hqn, hqp⟩ := hall
    have hpq : p * q ∣ n := ((Nat.coprime_primes hp hq).mpr hqp.symm).mul_dvd_of_dvd_of_dvd hpn hqn
    let s : Finset ℕ := {1, p, q, p*q}
    have hltp : p < p*q := by simpa using (Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos)
    have hltq : q < p*q := by simpa using (Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos)
    have h4 : s.card = 4 := by
      simp [s, ne_of_lt hp.one_lt, ne_of_lt hq.one_lt, ne_of_lt (hp.one_lt.trans hltp),
        hqp.symm, ne_of_lt hltp, ne_of_lt hltq]
    have hsub : s ⊆ n.divisors := by
      intro d hd
      apply Nat.mem_divisors.mpr
      refine ⟨?_, by omega⟩
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact one_dvd _
      · exact hpn
      · exact hqn
      · exact hpq
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : n ∈ s := by rw [heq]; exact Nat.mem_divisors_self _ (by omega)
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · omega
    · exact Or.inl (h ▸ hp)
    · exact Or.inl (h ▸ hq)
    · right; left
      rw [h, ← ArithmeticFunction.cardFactors_apply, ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
        ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hq]

private theorem divisors_bound {m : ℕ} (hm : InSeq m) (hp : m.Prime) : (m+2).divisors.card ≤ 4 := by
  have h6 : 6 ≤ m := by
    by_contra! h
    have hsmall : (m-2)/2 < 2 := by omega
    have hf : f m = 0 := by simp [f, Finset.Icc_eq_empty_of_lt hsmall]
    exact (show (0:ℕ) ≠ 3 by decide) (hf.symm.trans hm)
  have ho : ¬ 2 ∣ m := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have hk : 2 ∈ Finset.Icc 2 ((m-2)/2) := by simp; omega
  have hc : cnt m 2 ≤ 3 := (Finset.le_sup (f := cnt m) hk).trans_eq hm
  have hsub : (m+2).divisors.erase 1 ⊆ (m+2).divisors.filter (fun d => 1 < d ∧ 2 ∣ m+d) := by
    intro d hd
    obtain ⟨hd1, hdmem⟩ := Finset.mem_erase.mp hd
    have hdvd := (Nat.mem_divisors.mp hdmem).1
    have hpos := Nat.pos_of_mem_divisors hdmem
    have hodd : ¬ 2 ∣ d := fun h => by have := h.trans hdvd; omega
    exact Finset.mem_filter.mpr ⟨hdmem, by omega, by omega⟩
  have hcount := (Finset.card_le_card hsub).trans hc
  have hone := Finset.card_erase_add_one (Nat.one_mem_divisors.mpr (show m+2 ≠ 0 by omega))
  omega

end OMA.ChenDivisors

theorem OMA.solution : OMA.R_oeis_a225868_R1.H1 := by
  intro m hm hp
  exact OMA.ChenDivisors.classify (by omega) (OMA.ChenDivisors.divisors_bound hm hp)
