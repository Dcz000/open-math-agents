import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H2_R2

/-!
# Unit two-adic valuation

If `p` is an odd prime and `e` is even, or `p ≡ 1 mod 4`, then `p ^ e ≡ 1 mod 4`, so
`1 + p ^ e ≡ 2 mod 4`: even, but not divisible by `4`.  Hence its two-adic valuation
is exactly `1`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H2_R2.H1 := by
  intro p e hp h2 he
  -- `p` is odd
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two h2
  -- `p ^ 2 ≡ 1 [MOD 4]`
  have hsq : (p * p) % 4 = 1 := by
    have hpp : p * p = (2 * m + 1) * (2 * m + 1) := by rw [hm]
    have hexp : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by ring
    omega
  have hsqmod : (p * p) ≡ 1 [MOD 4] := hsq
  -- `p ^ e ≡ 1 [MOD 4]` in both cases
  have hpe : (p ^ e) % 4 = 1 := by
    rcases he with hev | hmod1
    · obtain ⟨k, hk⟩ := hev
      have hk' : e = k + k := by omega
      have hpp : p ^ (k + k) = (p * p) ^ k := by rw [mul_pow, ← pow_add]
      have hmodsq : ((p * p) ^ k) % 4 = 1 := by
        have h : ((p * p) ^ k) % 4 = (1 ^ k) % 4 := Nat.ModEq.pow k hsqmod
        simpa using h
      rw [hk', hpp, hmodsq]
    · have h1mod : p ≡ 1 [MOD 4] := hmod1
      have h : (p ^ e) % 4 = (1 ^ e) % 4 := Nat.ModEq.pow e h1mod
      simpa using h
  have hnz : 1 + p ^ e ≠ 0 := by omega
  have hmod4 : (1 + p ^ e) % 4 = 2 := by rw [Nat.add_mod, hpe]
  -- 2 divides it
  have hd2 : 2 ∣ 1 + p ^ e := by
    have key := Nat.div_add_mod (1 + p ^ e) 4
    rw [hmod4] at key
    refine ⟨2 * ((1 + p ^ e) / 4) + 1, ?_⟩
    omega
  -- but 4 does not
  have hd4 : ¬ (2 : ℕ) ^ 2 ∣ 1 + p ^ e := by
    intro d4
    have hmod40 : (1 + p ^ e) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp d4
    omega
  rw [Nat.factorization_def (n := 1 + p ^ e) (by decide)]
  have hk2 : (2 : ℕ) ≠ 1 := by decide
  have h1le : 1 ≤ padicValNat 2 (1 + p ^ e) :=
    (Nat.pow_dvd_iff_le_padicValNat hk2 hnz).mp (by simpa using hd2)
  have hlt : padicValNat 2 (1 + p ^ e) < 2 := by
    by_contra hge
    have h2le : 2 ≤ padicValNat 2 (1 + p ^ e) := by omega
    exact hd4 ((Nat.pow_dvd_iff_le_padicValNat hk2 hnz).mpr h2le)
  omega
