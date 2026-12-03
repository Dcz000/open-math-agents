import OMAStatements.S_mo_326493

/-!
# Reducing double-lamplighter Hilbert compression to finite metric estimates

The Hamming cube estimate proves the upper bound one half. For the lower bound,
H1 controls reduction modulo powers of two with parity pushforward on both lamp
layers. H2 asks for Hilbert embeddings of finite cyclic double lamplighters with
square-root graph distances. Geometrically weighted sums of the finite maps give
embeddings at every subcritical exponent.

Naor and Peres, *Lₚ compression, traveling salesmen, and stable walks*, Question 10.6.
Baudier, Motakis, Schlumprecht and Zsák, *Stochastic approximation of lamplighter
metrics*, Corollary 7, Bull. London Math. Soc. 54 (2022), 1804–1826.
-/

-- Credit: @Dcz000
namespace OMA.R_mo_326493_R1

open OMA.S_mo_326493 Filter
open scoped lp symmDiff InnerProductSpace BigOperators



/-- Parity reduction to the cyclic model of circumference 2^(n+3) is 1-Lipschitz
and preserves all distances at most 2^n. -/
def H1 : Prop :=
  ∀ (n : ℕ) (x y : OuterState),
    let B := ZMod (2 ^ (n + 3))
    let cycle : SimpleGraph B := SimpleGraph.fromRel fun i j => j = i + 1
    let push {A T : Type} [DecidableEq T] (π : A → T) (s : Finset A) : Finset T :=
      (s.image π).filter fun v => ((s.filter fun u => π u = v).card % 2) = 1
    let qi (z : InnerState) : Finset B × B := (push (fun i : ℤ => (i : B)) z.1, (z.2 : B))
    let qo (z : OuterState) := (push qi z.1, qi z.2)
    let d := (lampGraph (lampGraph cycle)).dist (qo x) (qo y)
    d ≤ iteratedGraph.dist x y ∧ (iteratedGraph.dist x y ≤ 2 ^ n → d = iteratedGraph.dist x y)

/-- The square roots of the finite cyclic double-lamplighter distances embed in
Hilbert space with subexponential distortion in the scale index. -/
def H2 : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
    let B := ZMod (2 ^ (n + 3))
    let I := Finset B × B
    let T := Finset I × I
    let cycle : SimpleGraph B := SimpleGraph.fromRel fun i j => j = i + 1
    ∃ F : T → ℓ²(ℕ, ℝ), ∀ u v : T,
      let d : ℝ := (lampGraph (lampGraph cycle)).dist u v
      c * a ^ n * Real.sqrt d ≤ dist (F u) (F v) ∧ dist (F u) (F v) ≤ Real.sqrt d

section GraphWalks

variable {V : Type} [DecidableEq V]

private theorem changedLampTriangle (A B C : Finset V) :
    (A ∆ C).card ≤ (A ∆ B).card + (B ∆ C).card := by
  have subset : A ∆ C ⊆ (A ∆ B) ∪ (B ∆ C) := by
    intro x hx
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
    by_cases h : x ∈ B <;> tauto
  exact (Finset.card_le_card subset).trans (Finset.card_union_le _ _)

private theorem changedLampsOnEdge {base : SimpleGraph V} {x y : Finset V × V}
    (h : (lampGraph base).Adj x y) : (x.1 ∆ y.1).card ≤ 1 := by
  have forward {a b : Finset V × V}
      (h : (a.1 = b.1 ∧ base.Adj a.2 b.2) ∨ (a.2 = b.2 ∧ b.1 = a.1 ∆ {a.2})) :
      (a.1 ∆ b.1).card ≤ 1 := by
    rcases h with ⟨heq, _⟩ | ⟨_, heq⟩ <;> simp [heq]
  rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_, h | h⟩
  · exact forward h
  · rw [symmDiff_comm]
    exact forward h

theorem changedLamps_le_walkLength {base : SimpleGraph V} {x y : Finset V × V}
    (w : (lampGraph base).Walk x y) : (x.1 ∆ y.1).card ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c h rest ih =>
    calc
      (a.1 ∆ c.1).card ≤ (a.1 ∆ b.1).card + (b.1 ∆ c.1).card := changedLampTriangle _ _ _
      _ ≤ 1 + rest.length := Nat.add_le_add (changedLampsOnEdge h) ih
      _ = _ := by simp [Nat.add_comm]

theorem changedLamps_le_dist {base : SimpleGraph V} {x y : Finset V × V}
    (h : (lampGraph base).Reachable x y) : (x.1 ∆ y.1).card ≤ (lampGraph base).dist x y := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
  exact hw ▸ changedLamps_le_walkLength w

theorem liftCursorWalk {base : SimpleGraph V} (A : Finset V) {x y : V}
    (p : base.Walk x y) :
    ∃ w : (lampGraph base).Walk (A, x) (A, y), w.length = p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y z h rest ih =>
    obtain ⟨w, hw⟩ := ih
    have step : (lampGraph base).Adj (A, x) (A, y) :=
      (SimpleGraph.fromRel_adj _ _ _).2
        ⟨fun hxy => h.ne (congrArg Prod.snd hxy), Or.inl (Or.inl ⟨rfl, h⟩)⟩
    exact ⟨.cons step w, by simp [hw]⟩

theorem toggleHere (base : SimpleGraph V) (A : Finset V) (v : V) :
    (lampGraph base).Adj (A, v) (A ∆ {v}, v) := by
  apply (SimpleGraph.fromRel_adj _ _ _).2
  refine ⟨?_, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  intro heq
  have hm := congrArg (fun s : Finset V => v ∈ s) (congrArg Prod.fst heq)
  by_cases hv : v ∈ A <;> simp [Finset.mem_symmDiff, hv] at hm

theorem toggleAt_walk {base : SimpleGraph V} (A : Finset V) {x v : V}
    (h : base.Reachable x v) :
    ∃ w : (lampGraph base).Walk (A, x) (A ∆ {v}, x), w.length = 2 * base.dist x v + 1 := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  obtain ⟨w₁, hw₁⟩ := liftCursorWalk A p
  obtain ⟨w₂, hw₂⟩ := liftCursorWalk (A ∆ {v}) p.reverse
  exact ⟨w₁.append (.cons (toggleHere base A v) w₂), by
    simp [hw₁, hw₂, hp, two_mul, Nat.add_comm, Nat.add_left_comm]⟩

theorem toggleAt_dist_le {base : SimpleGraph V} (A : Finset V) {x v : V}
    (h : base.Reachable x v) :
    (lampGraph base).dist (A, x) (A ∆ {v}, x) ≤ 2 * base.dist x v + 1 := by
  obtain ⟨w, hw⟩ := toggleAt_walk A h
  exact hw ▸ SimpleGraph.dist_le w

private theorem reachableConfiguration {base : SimpleGraph V} (hb : base.Connected)
    (x : V) (A : Finset V) : (lampGraph base).Reachable (∅, x) (A, x) := by
  induction A using Finset.induction_on with
  | empty => exact .rfl
  | @insert v A hv ih =>
    obtain ⟨w, _⟩ := toggleAt_walk A (hb x v)
    have added : A ∆ {v} = insert v A := by
      ext u
      by_cases h : u = v
      · subst u
        simp [Finset.mem_symmDiff, hv]
      · simp [Finset.mem_symmDiff, h]
    rw [← added]
    exact ih.trans ⟨w⟩

theorem lampGraph_connected {base : SimpleGraph V} (hb : base.Connected) :
    (lampGraph base).Connected := by
  obtain ⟨x⟩ := hb.nonempty
  refine (SimpleGraph.connected_iff_exists_forall_reachable (G := lampGraph base)).2 ⟨(∅, x), ?_⟩
  rintro ⟨A, y⟩
  obtain ⟨p⟩ := hb x y
  obtain ⟨w, _⟩ := liftCursorWalk A p
  exact (reachableConfiguration hb x A).trans ⟨w⟩

end GraphWalks

private theorem lineSucc (z : ℤ) : integerLine.Adj z (z + 1) :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨by omega, Or.inl rfl⟩

private theorem linePred (z : ℤ) : integerLine.Adj z (z - 1) :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨by omega, Or.inr (by omega)⟩

theorem line_connected : integerLine.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable integerLine).2 ⟨0, ?_⟩
  intro z
  induction z using Int.induction_on with
  | zero => exact .rfl
  | succ n ih => exact ih.trans (lineSucc (n : ℤ)).reachable
  | pred n ih => exact ih.trans (linePred (-(n : ℤ))).reachable

theorem inner_connected : (lampGraph integerLine).Connected := lampGraph_connected line_connected

theorem outer_connected : iteratedGraph.Connected := lampGraph_connected inner_connected

private theorem walkAlong (n : ℕ) :
    ∃ p : integerLine.Walk 0 (n : ℤ), p.length = n := by
  induction n with
  | zero => exact ⟨.nil, rfl⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨p.concat (lineSucc (n : ℤ)), by simp [hp]⟩

private theorem moveCursor (A : Finset ℤ) (n : ℕ) :
    (lampGraph integerLine).Adj (A, (n : ℤ)) (A, (n : ℤ) + 1) :=
  (SimpleGraph.fromRel_adj _ _ _).2
    ⟨fun he => (lineSucc (n : ℤ)).ne (congrArg Prod.snd he), Or.inl (Or.inl ⟨rfl, lineSucc n⟩)⟩

private theorem walkOut (n : ℕ) (A : Finset ℤ) (bounded : ∀ z ∈ A, 0 ≤ z ∧ z < (n : ℤ)) :
    ∃ w : (lampGraph integerLine).Walk ((∅, 0) : InnerState) (A, (n : ℤ)), w.length ≤ 2 * n := by
  induction n generalizing A with
  | zero =>
    have hA : A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have h := bounded z hz
      omega
    subst A
    exact ⟨.nil, by simp⟩
  | succ n ih =>
    have hsmall : ∀ z ∈ A.erase (n : ℤ), 0 ≤ z ∧ z < (n : ℤ) := by
      intro z hz
      obtain ⟨hn, hA⟩ := Finset.mem_erase.mp hz
      have h := bounded z hA
      exact ⟨h.1, by omega⟩
    obtain ⟨w, hw⟩ := ih (A.erase n) hsmall
    have switch : ∃ v : (lampGraph integerLine).Walk (A.erase n, (n : ℤ)) (A, (n : ℤ)), v.length ≤ 1 := by
      by_cases hn : (n : ℤ) ∈ A
      · have hA : A.erase (n : ℤ) ∆ {(n : ℤ)} = A := by
          ext z
          by_cases h : z = (n : ℤ)
          · subst z
            simp [Finset.mem_symmDiff, hn]
          · simp [Finset.mem_symmDiff, h]
        have toggle : (lampGraph integerLine).Adj (A.erase n, (n : ℤ)) (A, (n : ℤ)) := by
          simpa only [hA] using toggleHere integerLine (A.erase n) (n : ℤ)
        exact ⟨toggle.toWalk, by simp⟩
      · rw [Finset.erase_eq_of_notMem hn]
        exact ⟨.nil, by simp⟩
    obtain ⟨v, hv⟩ := switch
    refine ⟨w.append (v.concat (moveCursor A n)), ?_⟩
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat]
    omega

theorem finiteSupport_dist_le (k : ℕ) (A : Finset ℤ)
    (bounded : ∀ z ∈ A, 0 ≤ z ∧ z < (k : ℤ)) :
    (lampGraph integerLine).dist ((∅, 0) : InnerState) (A, 0) ≤ 3 * k := by
  obtain ⟨w, hw⟩ := walkOut k A bounded
  obtain ⟨p, hp⟩ := walkAlong k
  obtain ⟨v, hv⟩ := liftCursorWalk A p.reverse
  calc
    _ ≤ (w.append v).length := SimpleGraph.dist_le _
    _ ≤ _ := by rw [SimpleGraph.Walk.length_append, hv, SimpleGraph.Walk.length_reverse, hp]; omega

private theorem uniformHilbertCube {ι H : Type} [DecidableEq ι] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (F : (ι → Bool) → H) {D L : ℝ}
    (hD : 0 ≤ D) (diag : ∀ x, D ≤ dist (F x) (F (fun i => !(x i))))
    (side : ∀ i x, dist (F x) (F (Function.update x i (!(x i)))) ≤ L) :
    D ^ 2 ≤ (Fintype.card ι : ℝ) * L ^ 2 := by
  let cubeFlip (i : ι) (x : ι → Bool) := Function.update x i (!(x i))

  let cubeAntipode (x : ι → Bool) := fun i => !(x i)

  have quadrilateral (a b c d : H) :
      dist a c ^ 2 + dist b d ^ 2 ≤
        dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
    have hz := sq_nonneg ‖(a-b)+(c-d)‖
    simp only [norm_add_sq_real, norm_sub_sq_real, inner_sub_left, inner_sub_right] at hz
    simp only [dist_eq_norm, norm_sub_sq_real]
    rw [real_inner_comm a d]
    linarith

  let flipSet (s : Finset ι) (x : ι → Bool) : ι → Bool :=
    fun j => if j ∈ s then !(x j) else x j

  have flipSet_cancel (s t : Finset ι) (x : ι → Bool) :
      flipSet (s ∆ t) (flipSet s x) = flipSet t x := by
    funext j
    by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;>
      simp [flipSet,Finset.mem_symmDiff,hs,ht]

  have flipSet_empty (x : ι → Bool) : flipSet ∅ x = x := by
    funext j
    simp [flipSet]

  have flipSet_singleton (i : ι) (x : ι → Bool) : flipSet {i} x = cubeFlip i x := by
    funext j
    by_cases h : j = i <;> simp [flipSet,cubeFlip,h]

  have flipSet_univ (x : ι → Bool) : flipSet Finset.univ x = cubeAntipode x := by
    funext j
    simp [flipSet,cubeAntipode]

  let shift (s : Finset ι) : Equiv.Perm (ι → Bool) := {
    toFun := flipSet s
    invFun := flipSet s
    left_inv x := by funext j; by_cases h : j ∈ s <;> simp [flipSet,h]
    right_inv x := by funext j; by_cases h : j ∈ s <;> simp [flipSet,h] }

  let energy (f : (ι → Bool) → H) (s : Finset ι) : ℝ :=
    ∑ x : ι → Bool, dist (f x) (f (flipSet s x)) ^ 2

  have shifted_energy (f : (ι → Bool) → H) (s t : Finset ι) :
      (∑ x : ι → Bool, dist (f (flipSet s x)) (f (flipSet t x)) ^ 2) = energy f (s ∆ t) := by
    apply Fintype.sum_equiv (shift s)
    intro x
    change _ = dist (f (flipSet s x)) (f (flipSet (s ∆ t) (flipSet s x))) ^ 2
    rw [flipSet_cancel]

  have energy_subadd (f : (ι → Bool) → H) (s t : Finset ι) :
      energy f (s ∆ t) ≤ energy f s + energy f t := by
    have quad (x : ι → Bool) :=
      quadrilateral (f (flipSet ∅ x)) (f (flipSet s x)) (f (flipSet (s ∆ t) x)) (f (flipSet t x))
    have total := Finset.sum_le_sum (s := Finset.univ) (fun x _ => quad x)
    simp only [Finset.sum_add_distrib,shifted_energy] at total
    have left0 (w : Finset ι) : ∅ ∆ w = w := bot_symmDiff w
    have right0 (w : Finset ι) : w ∆ ∅ = w := symmDiff_bot w
    simp only [left0,right0,symmDiff_symmDiff_cancel_left,symmDiff_symmDiff_cancel_right] at total
    linarith

  have energy_le_singletons (f : (ι → Bool) → H) (s : Finset ι) :
      energy f s ≤ ∑ i ∈ s, energy f {i} := by
    induction s using Finset.induction_on with
    | empty => simp [energy,flipSet_empty]
    | @insert i s hi ih =>
      have eq : ({i} : Finset ι) ∆ s = insert i s := by
        rw [Finset.symmDiff_eq_union (Finset.disjoint_singleton_left.mpr hi),Finset.singleton_union]
      rw [Finset.sum_insert hi,←eq]
      exact (energy_subadd f {i} s).trans (add_le_add le_rfl ih)

  have antipodal_sum_le_edges (f : (ι → Bool) → H) :
      (∑ x : ι → Bool, dist (f x) (f (cubeAntipode x)) ^ 2) ≤
        ∑ i : ι, ∑ x : ι → Bool, dist (f x) (f (cubeFlip i x)) ^ 2 := by
    simpa only [energy,flipSet_univ,flipSet_singleton] using energy_le_singletons f Finset.univ

  have uniform_bound (f : (ι → Bool) → H) {D L : ℝ} (hD : 0 ≤ D)
      (hdiag : ∀ x, D ≤ dist (f x) (f (cubeAntipode x)))
      (hedge : ∀ i x, dist (f x) (f (cubeFlip i x)) ≤ L) :
      D ^ 2 ≤ (Fintype.card ι : ℝ) * L ^ 2 := by
    have lower := Finset.sum_le_sum (s := Finset.univ)
      (fun x _ => pow_le_pow_left₀ hD (hdiag x) 2)
    have upper := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
        pow_le_pow_left₀ dist_nonneg (hedge i x) 2))
    have total := (lower.trans (antipodal_sum_le_edges f)).trans upper
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
    have hv : (0 : ℝ) < Fintype.card (ι → Bool) := by exact_mod_cast Fintype.card_pos
    apply le_of_mul_le_mul_right (a := (Fintype.card (ι → Bool) : ℝ)) _ hv
    simpa only [mul_assoc,mul_comm,mul_left_comm] using total
  exact uniform_bound F hD diag side

private theorem cube_bound_forces_half (α c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ k : ℕ, (c * ((2 : ℝ) ^ k) ^ α) ^ 2 ≤ (2 : ℝ) ^ k * (C * (6 * (k : ℝ) + 1)) ^ 2) :
    α ≤ 1 / 2 := by
  by_contra! hα
  let B : ℝ := (2 : ℝ) ^ (2 * α - 1)
  have hB : 1 < B := Real.one_lt_rpow (by norm_num) (by linarith)
  have identity (k : ℕ) : (((2 : ℝ) ^ k) ^ α) ^ 2 = (2 : ℝ) ^ k * B ^ k := by
    calc
      (((2 : ℝ) ^ k) ^ α) ^ 2 = (2 : ℝ) ^ ((k : ℝ) * α * 2) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) k α,
          ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) ((k : ℝ) * α) 2]
        norm_num
      _ = (2 : ℝ) ^ ((k : ℝ) + (2 * α - 1) * k) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have reduced (k : ℕ) : c ^ 2 * B ^ k ≤ (C * (6 * (k : ℝ) + 1)) ^ 2 := by
    have hk := h k
    rw [mul_pow, identity] at hk
    apply le_of_mul_le_mul_right (a := (2 : ℝ) ^ k) _ (by positivity)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hk
  have polynomial (k : ℕ) (hk : 1 ≤ k) : c ^ 2 * B ^ k ≤ (7 * C) ^ 2 * (k : ℝ) ^ 2 := by
    have hn : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc
      _ ≤ (C * (6 * (k : ℝ) + 1)) ^ 2 := reduced k
      _ ≤ (C * (7 * (k : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hC.le) 2
      _ = _ := by ring
  have limit := tendsto_pow_const_div_const_pow_of_one_lt 2 hB
  have threshold : (0 : ℝ) < c ^ 2 / (7 * C) ^ 2 := by positivity
  obtain ⟨k, small, hk⟩ := ((limit.eventually_lt_const threshold).and (eventually_ge_atTop (1 : ℕ))).exists
  have hbpow : (0 : ℝ) < B ^ k := pow_pos (lt_trans zero_lt_one hB) _
  have hden : (0 : ℝ) < (7 * C) ^ 2 := by positivity
  have strict := (div_lt_div_iff₀ hbpow hden).mp small
  exact (not_lt_of_ge (polynomial k hk)) (by simpa only [mul_comm] using strict)

private theorem exponent_le_half {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : OuterState → H) (α c C : ℝ) (hα : 0 ≤ α) (hc : 0 < c) (hC : 0 < C)
    (bounds : ∀ x y : OuterState, x ≠ y →
      c * ((iteratedGraph.dist x y : ℝ) ^ α) ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ C * (iteratedGraph.dist x y : ℝ)) :
    α ≤ 1 / 2 := by
  let cubeFlip {ι : Type} [DecidableEq ι] (i : ι) (x : ι → Bool) := Function.update x i (!(x i))
  let cubeAntipode {ι : Type} (x : ι → Bool) := fun i => !(x i)
  let lit {ι V : Type} [Fintype ι] [DecidableEq V] (site : ι → V) (x : ι → Bool) : Finset V :=
    (Finset.univ.filter (fun i => x i = true)).image site

  have mem_lit_site {ι V : Type} [Fintype ι] [DecidableEq V]
      {site : ι → V} (hs : Function.Injective site) (x : ι → Bool) (i : ι) :
      site i ∈ lit site x ↔ x i = true := by
    classical
    simp [lit, hs.eq_iff]

  have not_mem_lit {ι V : Type} [Fintype ι] [DecidableEq V]
      {site : ι → V} {v : V} (h : ∀ i, site i ≠ v) (x : ι → Bool) :
      v ∉ lit site x := by
    intro hv
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hv
    exact h i he

  have lit_injective {ι V : Type} [Fintype ι] [DecidableEq V]
      {site : ι → V} (hs : Function.Injective site) : Function.Injective (lit site) := by
    intro x y eq
    funext i
    have h : x i = true ↔ y i = true := (mem_lit_site hs x i).symm.trans (eq ▸ mem_lit_site hs y i)
    cases hx : x i <;> cases hy : y i <;> simp_all

  have lit_flip {ι V : Type} [Fintype ι] [DecidableEq ι] [DecidableEq V]
      {site : ι → V} (hs : Function.Injective site) (x : ι → Bool) (i : ι) :
      lit site (cubeFlip i x) = lit site x ∆ {site i} := by
    classical
    ext v
    by_cases hv : ∃ j, site j = v
    · obtain ⟨j, rfl⟩ := hv
      by_cases h : j = i
      · subst j
        cases hi : x i <;> simp [Finset.mem_symmDiff, mem_lit_site hs, cubeFlip, hi]
      · simp [Finset.mem_symmDiff, mem_lit_site hs, hs.eq_iff, cubeFlip, h]
    · have hn : ∀ j, site j ≠ v := fun j hj => hv ⟨j, hj⟩
      simp [Finset.mem_symmDiff, not_mem_lit hn, (hn i).symm]

  have lit_antipode {ι V : Type} [Fintype ι] [DecidableEq V]
      {site : ι → V} (hs : Function.Injective site) (x : ι → Bool) :
      lit site x ∆ lit site (cubeAntipode x) = Finset.univ.image site := by
    classical
    ext v
    by_cases hv : ∃ j, site j = v
    · obtain ⟨j, rfl⟩ := hv
      have hmem : site j ∈ Finset.univ.image site := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      cases hj : x j <;> simp [Finset.mem_symmDiff, mem_lit_site hs, cubeAntipode, hj, hmem]
    · have hn : ∀ j, site j ≠ v := fun j hj => hv ⟨j, hj⟩
      simp [Finset.mem_symmDiff, not_mem_lit hn, hn]

  let integerSite {k : ℕ} (i : Fin k) : ℤ := i.val

  have integerSite_injective (k : ℕ) : Function.Injective (integerSite (k := k)) := by
    intro i j h
    apply Fin.ext
    change (i.val : ℤ) = (j.val : ℤ) at h
    exact_mod_cast h

  let innerSite {k : ℕ} (bits : Fin k → Bool) : InnerState :=
    (lit integerSite bits, 0)

  have innerSite_injective (k : ℕ) : Function.Injective (innerSite (k := k)) :=
    fun _ _ h => lit_injective (integerSite_injective k) (congrArg Prod.fst h)

  have innerSite_dist_le {k : ℕ} (bits : Fin k → Bool) :
      (lampGraph integerLine).dist ((∅, 0) : InnerState) (innerSite bits) ≤ 3 * k := by
    apply finiteSupport_dist_le
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨by change 0 ≤ (i.val : ℤ); omega, by change (i.val : ℤ) < k; exact_mod_cast i.isLt⟩

  let Coordinates (k : ℕ) := Fin k → Bool

  let vertex {k : ℕ} (x : Coordinates k → Bool) : OuterState := (lit innerSite x, ((∅, 0) : InnerState))

  have vertex_injective (k : ℕ) : Function.Injective (vertex (k := k)) :=
    fun _ _ h => lit_injective (innerSite_injective k) (congrArg Prod.fst h)

  have coordinates_card (k : ℕ) : Fintype.card (Coordinates k) = 2 ^ k := by
    simp [Coordinates]

  have edge_dist_le {k : ℕ} (x : Coordinates k → Bool) (i : Coordinates k) :
      iteratedGraph.dist (vertex x) (vertex (cubeFlip i x)) ≤ 6 * k + 1 := by
    have h := toggleAt_dist_le (lit innerSite x) (inner_connected ((∅, 0) : InnerState) (innerSite i))
    change iteratedGraph.dist (lit innerSite x, ((∅, 0) : InnerState)) (lit innerSite (cubeFlip i x), ((∅, 0) : InnerState)) ≤ _
    rw [lit_flip (innerSite_injective k)]
    exact h.trans (by have := innerSite_dist_le i; omega)

  have antipode_dist_ge {k : ℕ} (x : Coordinates k → Bool) :
      2 ^ k ≤ iteratedGraph.dist (vertex x) (vertex (cubeAntipode x)) := by
    have h := changedLamps_le_dist (outer_connected (vertex x) (vertex (cubeAntipode x)))
    change (lit innerSite x ∆ lit innerSite (cubeAntipode x)).card ≤ _ at h
    rwa [lit_antipode (innerSite_injective k), Finset.card_image_of_injective _ (innerSite_injective k),
      Finset.card_univ, coordinates_card] at h
  have upper (x y : OuterState) : dist (f x) (f y) ≤ C * (iteratedGraph.dist x y : ℝ) := by
    by_cases hxy : x = y
    · subst y
      simp
    · exact (bounds x y hxy).2
  apply cube_bound_forces_half α c C hc hC
  intro k
  let F : (Coordinates k → Bool) → H := fun x => f (vertex x)
  have hD : 0 ≤ c * ((2 : ℝ) ^ k) ^ α := by positivity
  have diag (x : Coordinates k → Bool) :
      c * ((2 : ℝ) ^ k) ^ α ≤ dist (F x) (F (cubeAntipode x)) := by
    have hd := antipode_dist_ge x
    have hne : vertex x ≠ vertex (cubeAntipode x) := by
      intro he
      rw [he, SimpleGraph.dist_self] at hd
      exact (not_le_of_gt (by positivity : 0 < (2 : ℕ) ^ k)) hd
    have hreal : (2 : ℝ) ^ k ≤ (iteratedGraph.dist (vertex x) (vertex (cubeAntipode x)) : ℝ) := by
      exact_mod_cast hd
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hreal hα) hc.le).trans
      (bounds _ _ hne).1
  have side (i : Coordinates k) (x : Coordinates k → Bool) :
      dist (F x) (F (cubeFlip i x)) ≤ C * (6 * (k : ℝ) + 1) := by
    have hreal : (iteratedGraph.dist (vertex x) (vertex (cubeFlip i x)) : ℝ) ≤ 6 * (k : ℝ) + 1 := by
      exact_mod_cast edge_dist_le x i
    exact (upper _ _).trans (mul_le_mul_of_nonneg_left hreal hC.le)
  simpa only [coordinates_card, Nat.cast_pow, Nat.cast_ofNat] using uniformHilbertCube F hD diag side

private theorem member_le_half {α : ℝ} (hα : α ∈ compressionExponents) :
    α ≤ 1 / 2 := by
  obtain ⟨ha, f, c, C, hc, hC, bounds⟩ := hα
  exact exponent_le_half f α c C ha hc hC bounds

private theorem compression_upper : sSup compressionExponents ≤ (1 / 2 : ℝ) := by
  by_cases hn : compressionExponents.Nonempty
  · exact csSup_le hn fun _ h => member_le_half h
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
    norm_num

private theorem scaleMaps (hlocal : H1) (hemb : H2)
    (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ F : ℕ → OuterState → ℓ²(ℕ, ℝ), ∀ n x y,
      let d := iteratedGraph.dist x y
      dist (F n x) (F n y) ≤ Real.sqrt (d : ℝ) ∧
        (d ≤ 2 ^ n → c * a ^ n * Real.sqrt (d : ℝ) ≤ dist (F n x) (F n y)) := by
  let Base (n : ℕ) := ZMod (2 ^ (n + 3))

  let FiniteInner (n : ℕ) := Finset (Base n) × Base n

  let FiniteOuter (n : ℕ) := Finset (FiniteInner n) × FiniteInner n

  let cycleGraph (n : ℕ) : SimpleGraph (Base n) :=
    SimpleGraph.fromRel fun i j => j = i + 1

  let finiteGraph (n : ℕ) : SimpleGraph (FiniteOuter n) :=
    lampGraph (lampGraph (cycleGraph n))

  let pushLamps {A B : Type} [DecidableEq B] (π : A → B) (s : Finset A) : Finset B :=
    (s.image π).filter fun y => ((s.filter fun x => π x = y).card % 2) = 1

  let innerQuotient (n : ℕ) (x : InnerState) : FiniteInner n :=
    (pushLamps (fun z : ℤ => (z : Base n)) x.1, (x.2 : Base n))

  let outerQuotient (n : ℕ) (x : OuterState) : FiniteOuter n :=
    (pushLamps (innerQuotient n) x.1, innerQuotient n x.2)
  obtain ⟨c, hc, hall⟩ := hemb a ha ha'
  choose f hf using hall
  refine ⟨c, hc, (fun n x => f n (outerQuotient n x)), ?_⟩
  intro n x y
  obtain ⟨upper, lower⟩ := hlocal n x y
  obtain ⟨h₁, h₂⟩ := hf n (outerQuotient n x) (outerQuotient n y)
  refine ⟨h₂.trans (Real.sqrt_le_sqrt (by exact_mod_cast upper)), ?_⟩
  intro hxy
  have he : (finiteGraph n).dist (outerQuotient n x) (outerQuotient n y) = iteratedGraph.dist x y := lower hxy
  have hlo : c * a ^ n * Real.sqrt ((finiteGraph n).dist (outerQuotient n x) (outerQuotient n y) : ℝ) ≤
      dist (f n (outerQuotient n x)) (f n (outerQuotient n y)) := h₁
  rw [he] at hlo
  exact hlo

private theorem subcritical_maps (hlocal : H1) (hfinite : H2)
    {α : ℝ} (hα : α < 1 / 2) :
    ∃ (f : OuterState → ℓ²(ℕ, ℝ)) (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ x y : OuterState, x ≠ y →
      c * ((iteratedGraph.dist x y : ℝ) ^ α) ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ C * (iteratedGraph.dist x y : ℝ) := by
  have sq_hasSum {E : Type} [NormedAddCommGroup E] (v : ℓ²(ℕ, E)) :
      HasSum (fun n : ℕ => ‖v n‖ ^ 2) (‖v‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) v

  have entries_summable (v : ℓ²(ℕ, ℓ²(ℕ, ℝ))) :
      Summable (fun ij : ℕ × ℕ => ‖(v ij.1) ij.2‖ ^ 2) := by
    apply (summable_prod_of_nonneg (fun ij => sq_nonneg ‖(v ij.1) ij.2‖)).2
    refine ⟨fun i => (sq_hasSum (v i)).summable, ?_⟩
    exact (sq_hasSum v).summable.congr fun i => (sq_hasSum (v i)).tsum_eq.symm

  let flatten (v : ℓ²(ℕ, ℓ²(ℕ, ℝ))) : ℓ²(ℕ, ℝ) :=
    ⟨fun j => (v (Nat.pairEquiv.symm j).1) (Nat.pairEquiv.symm j).2, by
      apply memℓp_gen
      have h := (Nat.pairEquiv.symm.summable_iff).2 (entries_summable v)
      simpa [Function.comp_def] using h⟩

  have norm_flatten (v : ℓ²(ℕ, ℓ²(ℕ, ℝ))) : ‖flatten v‖ = ‖v‖ := by
    have he : ‖flatten v‖ ^ 2 = ‖v‖ ^ 2 := by
      calc
        _ = ∑' j : ℕ, ‖(flatten v) j‖ ^ 2 := (sq_hasSum (flatten v)).tsum_eq.symm
        _ = ∑' ij : ℕ × ℕ, ‖(v ij.1) ij.2‖ ^ 2 :=
          Nat.pairEquiv.symm.tsum_eq (fun ij => ‖(v ij.1) ij.2‖ ^ 2)
        _ = ∑' i : ℕ, ∑' j : ℕ, ‖(v i) j‖ ^ 2 := (entries_summable v).tsum_prod
        _ = ∑' i : ℕ, ‖v i‖ ^ 2 := tsum_congr fun i => (sq_hasSum (v i)).tsum_eq
        _ = _ := (sq_hasSum v).tsum_eq
    nlinarith only [he, norm_nonneg (flatten v), norm_nonneg v]

  have dist_flatten (v w : ℓ²(ℕ, ℓ²(ℕ, ℝ))) : dist (flatten v) (flatten w) = dist v w := by
    have hsub : flatten v - flatten w = flatten (v - w) := by
      apply Subtype.ext
      funext i
      rfl
    simpa only [dist_eq_norm, hsub] using norm_flatten (v - w)

  have geom_factor {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
      Summable (fun n : ℕ => (a ^ 2) ^ n) := by
    apply summable_geometric_of_lt_one (sq_nonneg _)
    nlinarith only [ha, ha', mul_pos (by linarith : 0 < 1 - a) (by linarith : 0 < 1 + a)]

  have geom_majorant {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (R : ℝ) :
      Summable (fun n : ℕ => (a ^ n * R) ^ 2) := by
    have h := (geom_factor ha ha').mul_right (R ^ 2)
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm] using h

  let ofBound {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (v : ℕ → ℓ²(ℕ, ℝ))
      {R : ℝ} (bound : ∀ n, ‖v n‖ ≤ a ^ n * R) : ℓ²(ℕ, ℓ²(ℕ, ℝ)) :=
    ⟨v, by
      apply memℓp_gen
      have h := Summable.of_nonneg_of_le (fun n => sq_nonneg ‖v n‖)
        (fun n => pow_le_pow_left₀ (norm_nonneg _) (bound n) 2) (geom_majorant ha ha' R)
      simpa using h⟩

  let geomConstant (a : ℝ) : ℝ := Real.sqrt (∑' n : ℕ, (a ^ 2) ^ n)

  have norm_le_geom {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (v : ℓ²(ℕ, ℓ²(ℕ, ℝ))) {R : ℝ} (hR : 0 ≤ R)
      (bound : ∀ n, ‖v n‖ ≤ a ^ n * R) : ‖v‖ ≤ geomConstant a * R := by
    have hs : 0 ≤ ∑' n : ℕ, (a ^ 2) ^ n := tsum_nonneg fun n => pow_nonneg (sq_nonneg _) _
    have hsq : ‖v‖ ^ 2 ≤ (geomConstant a * R) ^ 2 := by
      calc
        _ = ∑' n : ℕ, ‖v n‖ ^ 2 := (sq_hasSum v).tsum_eq.symm
        _ ≤ ∑' n : ℕ, (a ^ n * R) ^ 2 :=
          (sq_hasSum v).summable.tsum_le_tsum
            (fun n => pow_le_pow_left₀ (norm_nonneg _) (bound n) 2) (geom_majorant ha ha' R)
        _ = (∑' n : ℕ, (a ^ 2) ^ n) * R ^ 2 := by
          simp only [mul_pow, ← pow_mul, Nat.mul_comm, tsum_mul_right]
        _ = _ := by dsimp only [geomConstant]; rw [mul_pow, Real.sq_sqrt hs]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR)).1 hsq
  let weight (α : ℝ) : ℝ := (2 : ℝ) ^ ((α - 1 / 2) / 2)

  have weight_pos (α : ℝ) : 0 < weight α := Real.rpow_pos_of_pos (by norm_num) _

  have weight_lt {α : ℝ} (hα : α < 1 / 2) : weight α < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

  have weight_scale (α : ℝ) (n : ℕ) :
      weight α ^ n * weight α ^ n = ((2 : ℝ) ^ n) ^ (α - 1 / 2) := by
    calc
      weight α ^ n * weight α ^ n = (weight α * weight α) ^ n := (mul_pow _ _ _).symm
      _ = ((2 : ℝ) ^ (α - 1 / 2)) ^ n := by
        unfold weight
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 2
        ring
      _ = _ := by
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring

  have scale_gain {α : ℝ} (hα : α < 1 / 2) {d n : ℕ} (hd : 0 < d) (hn : 2 ^ n ≤ 2 * d) :
      (2 : ℝ) ^ (α - 1 / 2) * (d : ℝ) ^ α ≤ weight α ^ n * weight α ^ n * Real.sqrt (d : ℝ) := by
    have hdp : 0 < (d : ℝ) := by exact_mod_cast hd
    have hnp : (2 : ℝ) ^ n ≤ 2 * (d : ℝ) := by exact_mod_cast hn
    have split : (d : ℝ) ^ α = (d : ℝ) ^ (α - 1 / 2) * (d : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hdp]
      congr 1
      ring
    calc
      _ = ((2 : ℝ) * d) ^ (α - 1 / 2) * Real.sqrt (d : ℝ) := by
        rw [split, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hdp.le, Real.sqrt_eq_rpow]
        ring
      _ ≤ ((2 : ℝ) ^ n) ^ (α - 1 / 2) * Real.sqrt (d : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) hnp (by linarith))
          (Real.sqrt_nonneg _)
      _ = _ := by rw [weight_scale]
  let a := weight α
  have ha : 0 < a := weight_pos α
  have ha' : a < 1 := weight_lt hα
  obtain ⟨c, hc, F, control⟩ := scaleMaps hlocal hfinite a ha ha'
  let base : OuterState := (∅, ((∅, 0) : InnerState))
  let vector (x : OuterState) (n : ℕ) : ℓ²(ℕ, ℝ) := a ^ n • (F n x - F n base)
  have vector_bound (x : OuterState) (n : ℕ) :
      ‖vector x n‖ ≤ a ^ n * Real.sqrt (iteratedGraph.dist x base : ℝ) := by
    dsimp only [vector]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha.le n), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (control n x base).1 (pow_nonneg ha.le _)
  let W (x : OuterState) : ℓ²(ℕ, ℓ²(ℕ, ℝ)) := ofBound ha.le ha' (vector x) (vector_bound x)
  have row_norm (x y : OuterState) (n : ℕ) :
      ‖(W x - W y) n‖ = a ^ n * dist (F n x) (F n y) := by
    change ‖a ^ n • (F n x - F n base) - a ^ n • (F n y - F n base)‖ = _
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg ha.le n), dist_eq_norm]
  have hconstant : 0 ≤ geomConstant a := Real.sqrt_nonneg _
  refine ⟨fun x => flatten (W x), c * (2 : ℝ) ^ (α - 1 / 2), geomConstant a + 1,
    mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _), by linarith, ?_⟩
  intro x y hxy
  let d := iteratedGraph.dist x y
  have hd : 0 < d := outer_connected.pos_dist_of_ne hxy
  have hdone : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdnn : 0 ≤ (d : ℝ) := by positivity
  let n := (Nat.log 2 d).succ
  have hbig : d ≤ 2 ^ n := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le
  have hsmall : 2 ^ n ≤ 2 * d := by
    change 2 ^ ((Nat.log 2 d) + 1) ≤ 2 * d
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hd.ne')
  rw [dist_flatten, dist_eq_norm]
  constructor
  · calc
      (c * (2 : ℝ) ^ (α - 1 / 2)) * (d : ℝ) ^ α =
          c * ((2 : ℝ) ^ (α - 1 / 2) * (d : ℝ) ^ α) := by ring
      _ ≤ c * (a ^ n * a ^ n * Real.sqrt (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (scale_gain hα hd hsmall) hc.le
      _ = a ^ n * (c * a ^ n * Real.sqrt (d : ℝ)) := by ring
      _ ≤ a ^ n * dist (F n x) (F n y) :=
        mul_le_mul_of_nonneg_left ((control n x y).2 hbig) (pow_nonneg ha.le n)
      _ = ‖(W x - W y) n‖ := (row_norm x y n).symm
      _ ≤ ‖W x - W y‖ := lp.norm_apply_le_norm (p := 2) (by norm_num) _ _
  · have full : ‖W x - W y‖ ≤ geomConstant a * Real.sqrt (d : ℝ) := by
      apply norm_le_geom ha.le ha' (W x - W y) (Real.sqrt_nonneg _)
      intro m
      rw [row_norm]
      exact mul_le_mul_of_nonneg_left (control m x y).1 (pow_nonneg ha.le m)
    calc
      _ ≤ geomConstant a * Real.sqrt (d : ℝ) := full
      _ ≤ geomConstant a * d := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_self_iff.2 (.inr hdone)) hconstant
      _ ≤ (geomConstant a + 1) * d := mul_le_mul_of_nonneg_right (by linarith) hdnn

theorem main : H1 → H2 → type_of% @OMA.S_mo_326493.main := by
  intro hlocal hfinite
  refine le_antisymm compression_upper ?_
  by_contra! hs
  let b := max (sSup compressionExponents) 0
  have hsb : sSup compressionExponents ≤ b := le_max_left _ _
  have hb0 : 0 ≤ b := le_max_right _ _
  have hb : b < 1 / 2 := max_lt hs (by norm_num)
  let α : ℝ := (b + 1 / 2) / 2
  have ha0 : 0 ≤ α := by dsimp [α]; linarith only [hb0]
  have ha : α < 1 / 2 := by dsimp [α]; linarith only [hb]
  have hsα : sSup compressionExponents < α := by dsimp [α]; linarith only [hsb, hb]
  obtain ⟨F, c, C, hc, hC, hbound⟩ := subcritical_maps hlocal hfinite ha
  have hmem : α ∈ compressionExponents := ⟨ha0, F, c, C, hc, hC, hbound⟩
  have bounded : BddAbove compressionExponents := ⟨1 / 2, fun _ h => member_le_half h⟩
  exact (not_lt_of_ge (le_csSup bounded hmem)) hsα

end OMA.R_mo_326493_R1
