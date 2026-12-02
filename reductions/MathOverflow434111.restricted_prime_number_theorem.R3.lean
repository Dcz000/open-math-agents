import FormalConjectures.Mathoverflow.«434111»

/-!
# A von Mangoldt reduction for prime values of sums of initial primes

At a prime p the weight Λ(p)/log(p) is one. At a proper prime power p^a it is
1/a, and outside prime powers it vanishes. Thus the weighted estimate and an
independent bound for proper prime powers among the sums imply the restricted
prime number theorem. The hypotheses concern all initial prime sums S(k),
including the first term. Credit: @Dcz000.
-/

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_R3

open ArithmeticFunction Asymptotics Filter MathOverflow434111

/-- A normalized Möbius divisor sum along the sequence, expressible without testing primality. -/
def H1 : Prop :=
  (fun n : ℕ => ∑ j ∈ Finset.Icc 1 n,
    -(∑ d ∈ (S j).divisors, (moebius d : ℝ) * Real.log d) / Real.log (S j))
    ~[atTop] (fun n : ℕ => (n : ℝ) / (2 * Real.log n))

/-- Higher prime powers among the sums occur on a smaller scale than n/log(n). -/
def H2 : Prop :=
  (fun n : ℕ => (((Finset.Icc 1 n).filter (fun j => IsPrimePow (S j) ∧ ¬ (S j).Prime)).card : ℝ))
    =o[atTop] (fun n : ℕ => (n : ℝ) / (2 * Real.log n))

lemma divisor_weight (m : ℕ) :
    -(∑ d ∈ m.divisors, (moebius d : ℝ) * Real.log d) = vonMangoldt m := by
  have identity : (∑ d ∈ m.divisors, (moebius d : ℝ) * Real.log d) = -vonMangoldt m :=
    sum_moebius_mul_log_eq
  rw [identity, neg_neg]

lemma weight_bounds (m : ℕ) :
    (if m.Prime then (1 : ℝ) else 0) ≤ vonMangoldt m / Real.log m ∧
    vonMangoldt m / Real.log m ≤ (if m.Prime then (1 : ℝ) else 0) +
      (if IsPrimePow m ∧ ¬ m.Prime then (1 : ℝ) else 0) := by
  by_cases hp : m.Prime
  · have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast hp.one_lt)
    simp [hp, vonMangoldt_apply_prime hp, hlog.ne']
  · by_cases hpower : IsPrimePow m
    · have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast hpower.one_lt)
      have hlo := div_nonneg (vonMangoldt_nonneg (n := m)) hlog.le
      have hhi := (div_le_one hlog).2 (vonMangoldt_le_log (n := m))
      simpa [hp, hpower] using And.intro hlo hhi
    · simp [hp, hpower, vonMangoldt_eq_zero_iff.mpr hpower]

theorem main : H1 → H2 → type_of% @MathOverflow434111.restricted_prime_number_theorem := by
  intro hdiv he
  let W := fun n : ℕ => ∑ j ∈ Finset.Icc 1 n, vonMangoldt (S j) / Real.log (S j)
  let P := fun n : ℕ => (piRestricted n : ℝ)
  let E := fun n : ℕ => (((Finset.Icc 1 n).filter (fun j => IsPrimePow (S j) ∧ ¬ (S j).Prime)).card : ℝ)
  let scale := fun n : ℕ => (n : ℝ) / (2 * Real.log n)
  have hw : W ~[atTop] scale := by
    simpa only [H1, divisor_weight, W, scale] using hdiv
  change E =o[atTop] scale at he
  change P ~[atTop] scale
  have bound : (W - P) =O[atTop] E := by
    apply IsBigO.of_norm_le
    intro n
    have lower : P n ≤ W n := by
      have h := Finset.sum_le_sum (s := Finset.Icc 1 n)
        (fun j _ => (weight_bounds (S j)).1)
      simpa only [P, W, piRestricted, Finset.sum_boole] using h
    have upper : W n ≤ P n + E n := by
      have h := Finset.sum_le_sum (s := Finset.Icc 1 n)
        (fun j _ => (weight_bounds (S j)).2)
      simpa only [W, P, E, piRestricted, Finset.sum_add_distrib, Finset.sum_boole] using h
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr lower)]
    linarith
  simpa only [sub_sub_cancel] using hw.sub_isLittleO (bound.trans_isLittleO he)

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_R3
