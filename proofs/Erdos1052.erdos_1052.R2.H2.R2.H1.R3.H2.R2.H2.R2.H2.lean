import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H2_R2
import Mathlib.Data.Nat.Factorization.Basic

-- If p is 3 mod 4 and e is odd, then p^e is 3 mod 4, so 4 divides 1 + p^e.

private theorem odd_pow_mod_four {p k : ℕ} (h : p % 4 = 3) : p ^ (2 * k + 1) % 4 = 3 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hk : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
    have hsq : p ^ 2 % 4 = 1 := by
      rw [pow_two, Nat.mul_mod, h]
    rw [hk, pow_add, Nat.mul_mod, ih, hsq]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H2_R2.H2 := by
  intro p e _ _ hmod hodd
  obtain ⟨k, rfl⟩ := hodd
  have hpow : p ^ (2 * k + 1) % 4 = 3 := odd_pow_mod_four hmod
  have hdiv : 4 ∣ 1 + p ^ (2 * k + 1) := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hle := (Nat.factorization_le_iff_dvd (by decide : (4 : ℕ) ≠ 0)
    (by omega : 1 + p ^ (2 * k + 1) ≠ 0)).2 hdiv
  have h4 : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  have := hle 2
  simpa [h4] using this

