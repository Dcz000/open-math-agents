import FormalConjectures.ErdosProblems.«357»

/-! For d = floor(sqrt(n)), the d terms 1 + (d+1)i lie in [1,n].
Their sum over an interval determines its cardinality modulo d+1.
The equal-cardinality interval comparison follows the previously merged proof. -/

noncomputable def OMA.answer : ℕ → ℝ := fun n ↦ √(n : ℝ) / Real.log (n : ℝ)

open Finset Filter Asymptotics in
theorem OMA.solution :
    Erdos357.erdos_357.parts.ii.littleO_version.answer = OMA.answer →
      type_of% @Erdos357.erdos_357.parts.ii.littleO_version := by
  intro h; rw [h]
  refine (show (fun n : ℕ ↦ √(n : ℝ) / Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ √(n : ℝ)) by
    simpa [div_eq_mul_inv] using (isBigO_refl (fun n : ℕ ↦ √(n : ℝ)) atTop).mul_isLittleO
      ((isLittleO_one_iff ℝ).2 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop)).trans_isBigO
    (IsBigO.of_bound 2 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  let a (i : Fin n.sqrt) : ℤ := (n.sqrt + 1 : ℤ) * i.val + 1
  have ha : StrictMono a := fun i j h => add_lt_add_left
    (mul_lt_mul_of_pos_left (show (i.val : ℤ) < j.val by exact_mod_cast h)
      (by positivity : (0 : ℤ) < n.sqrt + 1)) 1
  have hle : n.sqrt ≤ Erdos357.f n := by
    refine le_csSup ⟨n, ?_⟩ ⟨a, ?_, ha, ?_⟩
    · rintro k ⟨b, hR, hM, _⟩
      have := (card_image_of_injective univ hM.injective).symm.trans_le <|
        card_le_card (image_subset_iff.2 fun i _ => mem_Icc.2 (hR ⟨i, rfl⟩) : univ.image b ⊆ Icc (1 : ℤ) n)
      simpa [Int.card_Icc] using this
    · rintro _ ⟨i, rfl⟩
      have hi : (i.val : ℤ) + 1 ≤ n.sqrt := by exact_mod_cast i.isLt
      have hn' : (n.sqrt : ℤ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
      exact ⟨le_add_of_nonneg_left (by positivity), by
        dsimp [a]; nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ n.sqrt + 1) (sub_nonneg.mpr hi)]⟩
    · intro J hJ K hK hsum
      have residue (S : Finset (Fin n.sqrt)) :
          (∑ i ∈ S, a i) % (n.sqrt + 1 : ℤ) = S.card := by
        have h : S.card ≤ n.sqrt := by simpa using card_le_univ S
        simp [a, sum_add_distrib, ← mul_sum, Int.emod_eq_of_lt (by positivity : 0 ≤ (S.card : ℤ)) (by omega : (S.card : ℤ) < n.sqrt + 1)]
      have hcard : J.card = K.card := by
        exact_mod_cast (residue J).symm.trans ((congrArg (fun z : ℤ => z % _) hsum).trans (residue K))
      by_contra hne
      have hstep {A B : Finset (Fin n.sqrt)} (hA : (A : Set (Fin n.sqrt)).OrdConnected) (hc : A.card = B.card)
          (hs : ∑ i ∈ A, a i = ∑ i ∈ B, a i) (h1 : (A \ B).Nonempty) (h2 : (B \ A).Nonempty)
          (hxy : (A \ B).min' h1 < (B \ A).min' h2) : False := by
        set y := (B \ A).min' h2
        have h1s : ∑ i ∈ A \ B, a i < (A \ B).card • a y := by
          simpa only [sum_const] using sum_lt_sum_of_nonempty h1 (f := a) (g := fun _ => a y) fun i hi => ha <| by
            by_contra! h
            exact (mem_sdiff.1 (min'_mem _ h2)).2 (hA.out (mem_sdiff.1 (min'_mem _ h1)).1 (mem_sdiff.1 hi).1 ⟨hxy.le, h⟩)
        have h2s : (B \ A).card • a y ≤ ∑ j ∈ B \ A, a j := by
          simpa only [sum_const] using sum_le_sum (s := B \ A) (f := fun _ => a y) (g := a) fun j hj => ha.monotone (min'_le _ _ hj)
        rw [card_sdiff_comm hc] at h1s
        exact (h1s.trans_le h2s).ne (sum_sdiff_eq_sum_sdiff_iff.2 hs)
      have h1 : (J \ K).Nonempty := sdiff_nonempty.2 fun h => hne (eq_of_subset_of_card_le h hcard.ge)
      have h2 : (K \ J).Nonempty := sdiff_nonempty.2 fun h => hne (eq_of_subset_of_card_le h hcard.le).symm
      rcases lt_trichotomy ((J \ K).min' h1) ((K \ J).min' h2) with h | h | h
      · exact hstep hJ hcard hsum h1 h2 h
      · exact (mem_sdiff.1 (min'_mem _ h1)).2 (h ▸ (mem_sdiff.1 (min'_mem _ h2)).1)
      · exact hstep hK hcard.symm hsum.symm h2 h1 h
  have hsq : √(n : ℝ) < n.sqrt + 1 := (Real.sqrt_lt' (by positivity)).2 <| by
    exact_mod_cast (by simpa [sq] using Nat.lt_succ_sqrt n : n < (n.sqrt + 1) ^ 2)
  have : (n.sqrt : ℝ) ≤ Erdos357.f n := by exact_mod_cast hle
  have : (1 : ℝ) ≤ n.sqrt := by exact_mod_cast Nat.sqrt_pos.2 hn
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using
    (by nlinarith : √(n : ℝ) ≤ 2 * (Erdos357.f n : ℝ))
