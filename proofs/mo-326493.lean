import OMAStatements.S_mo_326493
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
# The Hilbert compression exponent of the iterated lamplighter

A Hamming cube on exponentially many available lamp sites bounds the compression
exponent from above. For the other direction, quotienting the integer line by
large powers of two preserves short distances through both layers of lamps.
Randomly shifted dyadic blocks on the quotient give finite Hilbert embeddings.
Geometrically weighted sums of these maps realize each exponent below one half.

Source: https://mathoverflow.net/questions/326493
See also Naor and Peres, *Lₚ compression, traveling salesmen, and stable walks*,
§1 and Question 10.6. The Hilbert embeddings below are constructed directly.

Credit: @Dcz000
-/

namespace OMA.LamplighterCompression

open OMA.S_mo_326493 Filter
open scoped lp symmDiff InnerProductSpace BigOperators

/-- Parity reduction to the cyclic model of circumference 2^(n+3) is 1-Lipschitz
and preserves all distances at most 2^n. -/
def LocalQuotientIsometry : Prop :=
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
def FiniteHilbertBounds : Prop :=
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

private theorem scaleMaps (hlocal : LocalQuotientIsometry) (hemb : FiniteHilbertBounds)
    (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ F : ℕ → OuterState → ℓ²(ℕ, ℝ), ∀ n x y,
      let d := iteratedGraph.dist x y
      dist (F n x) (F n y) ≤ Real.sqrt (d : ℝ) ∧
        (d ≤ 2 ^ n → c * a ^ n * Real.sqrt (d : ℝ) ≤ dist (F n x) (F n y)) := by
  let Base (n : ℕ) := ZMod (2 ^ (n + 3))

  let FiniteInner (n : ℕ) := Finset (Base n) × Base n

  let FiniteOuter (n : ℕ) := Finset (FiniteInner n) × FiniteInner n

  let cyclicBaseGraph (n : ℕ) : SimpleGraph (Base n) :=
    SimpleGraph.fromRel fun i j => j = i + 1

  let finiteGraph (n : ℕ) : SimpleGraph (FiniteOuter n) :=
    lampGraph (lampGraph (cyclicBaseGraph n))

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

private theorem subcritical_maps (hlocal : LocalQuotientIsometry) (hfinite : FiniteHilbertBounds)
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

theorem compression_of_finite_bounds : LocalQuotientIsometry → FiniteHilbertBounds → type_of% @OMA.S_mo_326493.main := by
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

end OMA.LamplighterCompression

namespace OMA.LamplighterWindow

open OMA.S_mo_326493 OMA.LamplighterCompression SimpleGraph
open scoped symmDiff

private abbrev outerGraph := lampGraph (lampGraph integerLine)

/-- A cyclic base whose circumference is eight times the comparison radius. -/
abbrev Base (n : ℕ) := ZMod (2 ^ (n + 3))
abbrev FiniteInner (n : ℕ) := Finset (Base n) × Base n
abbrev FiniteOuter (n : ℕ) := Finset (FiniteInner n) × FiniteInner n
abbrev cyclicBaseGraph (n : ℕ) : SimpleGraph (Base n) :=
  SimpleGraph.fromRel fun i j => j = i + 1
abbrev finiteGraph (n : ℕ) : SimpleGraph (FiniteOuter n) :=
  lampGraph (lampGraph (cyclicBaseGraph n))

/-- Binary lamps on the same fiber cancel in pairs. -/
def pushLamps {A B : Type*} [DecidableEq B] (π : A → B) (s : Finset A) : Finset B :=
  (s.image π).filter fun y => ((s.filter fun x => π x = y).card % 2) = 1

def innerQuotient (n : ℕ) (x : InnerState) : FiniteInner n :=
  (pushLamps (fun z : ℤ => (z : Base n)) x.1, (x.2 : Base n))

def outerQuotient (n : ℕ) (x : OuterState) : FiniteOuter n :=
  (pushLamps (innerQuotient n) x.1, innerQuotient n x.2)

section Parity

variable {A B : Type} [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] in
theorem mem_pushLamps (π : A → B) (s : Finset A) (y : B) :
    y ∈ pushLamps π s ↔ (s.filter (fun x => π x = y)).card % 2 = 1 := by
  rw [pushLamps,Finset.mem_filter]
  refine ⟨And.right,fun odd => ⟨?_,odd⟩⟩
  have pos : 0 < (s.filter (fun x => π x = y)).card := by omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp pos
  exact Finset.mem_image.mpr ⟨a,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩

private theorem card_diff_balance (s t : Finset A) :
    (s ∆ t).card + 2*(s ∩ t).card = s.card + t.card := by
  have hs := Finset.card_sdiff_add_card_inter s t
  have ht := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at ht
  have dis : Disjoint (s \ t) (t \ s) :=
    Finset.disjoint_left.mpr fun _ hst hts => (Finset.mem_sdiff.mp hst).2 (Finset.mem_sdiff.mp hts).1
  rw [Finset.symmDiff_def,Finset.card_union_of_disjoint dis]
  omega

theorem pushLamps_symmDiff (π : A → B) (s t : Finset A) :
    pushLamps π (s ∆ t) = pushLamps π s ∆ pushLamps π t := by
  ext y
  have eq : (s ∆ t).filter (fun x => π x = y) =
      s.filter (fun x => π x = y) ∆ t.filter (fun x => π x = y) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_symmDiff]
    tauto
  simp only [Finset.mem_symmDiff,mem_pushLamps,eq]
  have h := card_diff_balance (s.filter (fun x => π x = y)) (t.filter (fun x => π x = y))
  omega

omit [DecidableEq A] in
theorem pushLamps_singleton (π : A → B) (a : A) : pushLamps π {a} = {π a} := by
  ext y
  rw [mem_pushLamps,Finset.filter_singleton,Finset.mem_singleton]
  by_cases h : π a = y
  · subst y
    simp
  · simp [h,Ne.symm h]

theorem pushLamps_toggle (π : A → B) (s : Finset A) (a : A) :
    pushLamps π (s ∆ {a}) = pushLamps π s ∆ {π a} := by
  rw [pushLamps_symmDiff,pushLamps_singleton]

omit [DecidableEq A] in
theorem pushLamps_eq_image (π : A → B) (s : Finset A) (hinj : Set.InjOn π (s : Set A)) :
    pushLamps π s = s.image π := by
  apply Finset.Subset.antisymm (Finset.filter_subset _ _) ?_
  intro y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
  have eq : s.filter (fun x => π x = π a) = {a} := by
    ext v
    rw [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun h => hinj h.1 ha h.2,by rintro rfl; exact ⟨ha,rfl⟩⟩
  apply (mem_pushLamps π s (π a)).2
  rw [eq,Finset.card_singleton]

theorem eq_of_pushLamps_eq {π : A → B} {s t : Finset A} (eq : pushLamps π s = pushLamps π t)
    (hinj : Set.InjOn π ((s ∆ t : Finset A) : Set A)) : s = t := by
  have h : pushLamps π (s ∆ t) = ∅ := by rw [pushLamps_symmDiff,eq]; simp
  rw [pushLamps_eq_image π _ hinj] at h
  exact Finset.symmDiff_eq_empty.mp (Finset.image_eq_empty.mp h)

def lampMap (π : A → B) (s : Finset A × A) : Finset B × B := (pushLamps π s.1, π s.2)

def lampRegion (initial : Finset A) (S : Set A) : Set (Finset A × A) :=
  {z | z.2 ∈ S ∧ ∀ a ∈ z.1 ∆ initial, a ∈ S}

theorem lampRegion_mono (initial : Finset A) {S T : Set A} (sub : S ⊆ T) :
    lampRegion initial S ⊆ lampRegion initial T :=
  fun _ h => ⟨sub h.1,fun a ha => sub (h.2 a ha)⟩

theorem initial_mem_lampRegion (initial : Finset A) {S : Set A} {a : A} (ha : a ∈ S) :
    (initial,a) ∈ lampRegion initial S := ⟨ha,by simp⟩

theorem lampMap_injOn {π : A → B} {S : Set A} (initial : Finset A) (hinj : Set.InjOn π S) :
    Set.InjOn (lampMap π) (lampRegion initial S) := by
  intro z hz w hw he
  have eq : z.1 = w.1 := by
    apply eq_of_pushLamps_eq (congrArg Prod.fst he)
    apply hinj.mono
    intro a ha
    have h : a ∈ z.1 ∆ initial ∨ a ∈ w.1 ∆ initial := by
      change a ∈ z.1 ∆ w.1 at ha
      simp only [Finset.mem_symmDiff] at ha ⊢
      by_cases a ∈ initial <;> tauto
    exact h.elim (hz.2 a) (hw.2 a)
  exact Prod.ext eq (hinj hz.1 hw.1 (congrArg Prod.snd he))


end Parity

section Lifting

variable {A B : Type} [DecidableEq A] [DecidableEq B]

theorem lamp_adj_iff {G : SimpleGraph A} {x y : Finset A × A} :
    (lampGraph G).Adj x y ↔ (x.1 = y.1 ∧ G.Adj x.2 y.2) ∨ (x.2 = y.2 ∧ y.1 = x.1 ∆ {x.2}) := by
  constructor
  · intro edge
    rcases (SimpleGraph.fromRel_adj _ _ _).1 edge with ⟨_,h | h⟩
    · exact h
    · rcases h with ⟨hA,hv⟩ | ⟨hv,hA⟩
      · exact Or.inl ⟨hA.symm,hv.symm⟩
      · exact Or.inr ⟨hv.symm, by rw [hA,←hv,symmDiff_symmDiff_cancel_right]⟩
  · rintro (⟨hA,hv⟩ | ⟨hv,hA⟩)
    · exact (SimpleGraph.fromRel_adj _ _ _).2
        ⟨fun e => hv.ne (congrArg Prod.snd e),Or.inl (Or.inl ⟨hA,hv⟩)⟩
    · have he : y = (x.1 ∆ {x.2},x.2) := Prod.ext hA hv.symm
      rw [he]
      exact toggleHere G x.1 x.2

def lampHom {G : SimpleGraph A} {J : SimpleGraph B} (π : G →g J) :
    lampGraph G →g lampGraph J where
  toFun := lampMap π
  map_rel' := by
    intro x y edge
    apply lamp_adj_iff.mpr
    rcases lamp_adj_iff.mp edge with ⟨hA,ha⟩ | ⟨ha,hA⟩
    · exact Or.inl ⟨congrArg (pushLamps π) hA,π.map_rel' ha⟩
    · exact Or.inr ⟨congrArg π ha,(congrArg (pushLamps π) hA).trans (pushLamps_toggle π _ _)⟩

def LiftsNeighbors {G : SimpleGraph A} {J : SimpleGraph B} (π : G →g J) : Prop :=
  ∀ x y, J.Adj (π x) y → ∃ a, G.Adj x a ∧ π a = y

theorem lamp_liftsNeighbors {G : SimpleGraph A} {J : SimpleGraph B} {π : G →g J}
    (lift : LiftsNeighbors π) : LiftsNeighbors (lampHom π) := by
  intro x y edge
  rcases lamp_adj_iff.mp edge with ⟨hA,ha⟩ | ⟨ha,hA⟩
  · obtain ⟨a,hadj,he⟩ := lift x.2 y.2 ha
    exact ⟨(x.1,a),lamp_adj_iff.mpr (Or.inl ⟨rfl,hadj⟩),Prod.ext hA he⟩
  · refine ⟨(x.1 ∆ {x.2},x.2),toggleHere G _ _,Prod.ext ?_ ha⟩
    exact (pushLamps_toggle π _ _).trans hA.symm

omit [DecidableEq A] [DecidableEq B] in
theorem lifts_walk {G : SimpleGraph A} {J : SimpleGraph B} {π : G →g J}
    (lift : LiftsNeighbors π) {u v : B} (w : J.Walk u v) (x : A) (hx : π x = u) :
    ∃ y, π y = v ∧ ∃ p : G.Walk x y, p.length = w.length := by
  induction w generalizing x with
  | nil => exact ⟨x,hx,.nil,rfl⟩
  | @cons u a v h tail ih =>
    obtain ⟨b,hxb,hb⟩ := lift x a (by simpa only [hx] using h)
    obtain ⟨y,hy,p,hp⟩ := ih b hb
    exact ⟨y,hy,.cons hxb p,by simp [hp]⟩

private theorem cycle_succ (n : ℕ) (z : Base n) : (cyclicBaseGraph n).Adj z (z+1) := by
  have : Nontrivial (Base n) := ZMod.nontrivial_iff.mpr (ne_of_gt
    (Nat.one_lt_pow (by omega : n+3 ≠ 0) (by decide : 1 < 2)))
  exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨by simp,Or.inl rfl⟩

def lineHom (n : ℕ) : integerLine →g cyclicBaseGraph n where
  toFun z := (z : Base n)
  map_rel' := by
    intro x y h
    rcases (SimpleGraph.fromRel_adj _ _ _).1 h with ⟨_,e | e⟩
    · subst y
      simpa only [Int.cast_add,Int.cast_one] using cycle_succ n (x : Base n)
    · subst x
      simpa only [Int.cast_add,Int.cast_one] using (cycle_succ n (y : Base n)).symm

theorem line_liftsNeighbors (n : ℕ) : LiftsNeighbors (lineHom n) := by
  intro x y edge
  rcases (SimpleGraph.fromRel_adj _ _ _).1 edge with ⟨_,e | e⟩
  · refine ⟨x+1,(SimpleGraph.fromRel_adj _ _ _).2 ⟨by omega,Or.inl rfl⟩,?_⟩
    change (↑(x+1) : Base n) = y
    change y = (x : Base n)+1 at e
    rw [e,Int.cast_add,Int.cast_one]
  · refine ⟨x-1,(SimpleGraph.fromRel_adj _ _ _).2 ⟨by omega,Or.inr (by omega)⟩,?_⟩
    change (↑(x-1) : Base n) = y
    change (x : Base n) = y+1 at e
    rw [Int.cast_sub,Int.cast_one,e,add_sub_cancel_right]

def outerHom (n : ℕ) : outerGraph →g finiteGraph n := lampHom (lampHom (lineHom n))

theorem outerHom_apply (n : ℕ) (x : OuterState) : outerHom n x = outerQuotient n x := rfl

theorem outer_liftsNeighbors (n : ℕ) : LiftsNeighbors (outerHom n) :=
  lamp_liftsNeighbors (lamp_liftsNeighbors (line_liftsNeighbors n))


end Lifting

private def window (c : ℤ) (k : ℕ) : Set ℤ := Set.Icc (c-(k : ℤ)) (c+(k : ℤ))

private theorem window_mono (c : ℤ) {k r : ℕ} (h : k ≤ r) : window c k ⊆ window c r := by
  rintro z ⟨h₁,h₂⟩
  change c - (k : ℤ) ≤ z at h₁
  change z ≤ c + (k : ℤ) at h₂
  change c - (r : ℤ) ≤ z ∧ z ≤ c + (r : ℤ)
  omega

private theorem line_step (c : ℤ) (k : ℕ) {x y : ℤ} (hx : x ∈ window c k)
    (edge : integerLine.Adj x y) : y ∈ window c (k+1) := by
  obtain ⟨lo,hi⟩ := hx
  change c - (k : ℤ) ≤ x at lo
  change x ≤ c + (k : ℤ) at hi
  change c - ((k+1 : ℕ) : ℤ) ≤ y ∧ y ≤ c + ((k+1 : ℕ) : ℤ)
  rcases (SimpleGraph.fromRel_adj _ _ _).mp edge with ⟨_, h | h⟩ <;> omega

private theorem cast_window_inj (n : ℕ) (c : ℤ) :
    Set.InjOn (fun z : ℤ => (z : Base n)) (window c (2^n)) := by
  rintro a ⟨la,ha⟩ b ⟨lb,hb⟩ eq
  let r : ℕ := 2^n
  change c - (r : ℤ) ≤ a at la
  change a ≤ c + (r : ℤ) at ha
  change c - (r : ℤ) ≤ b at lb
  change b ≤ c + (r : ℤ) at hb
  have hr : 0 < (r : ℤ) := by dsimp [r]; positivity
  have hm : ((2^(n+3) : ℕ) : ℤ) = 8*(r : ℤ) := by dsimp [r]; rw [pow_add]; push_cast; ring
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (2^(n+3))).mp eq
  rw [hm] at hd
  rcases le_total a b with h | h
  · have he := Int.eq_zero_of_dvd_of_nonneg_of_lt (show 0 ≤ b-a by omega) (show b-a < 8*(r : ℤ) by omega) hd
    omega
  · have rev : 8*(r : ℤ) ∣ a-b := dvd_sub_comm.mp hd
    have he := Int.eq_zero_of_dvd_of_nonneg_of_lt (show 0 ≤ a-b by omega) (show a-b < 8*(r : ℤ) by omega) rev
    omega

private theorem advance_lamp {A : Type} [DecidableEq A] {G : SimpleGraph A}
    (S : ℕ → Set A) (grow : ∀ k, S k ⊆ S (k+1))
    (move : ∀ k {a b}, a ∈ S k → G.Adj a b → b ∈ S (k+1)) (initial : Finset A) :
    ∀ k {x y}, x ∈ lampRegion initial (S k) → (lampGraph G).Adj x y →
      y ∈ lampRegion initial (S (k+1)) := by
  intro k x y hx edge
  rcases lamp_adj_iff.mp edge with ⟨hA,hmove⟩ | ⟨hpos,hA⟩
  · refine ⟨move k hx.1 hmove,?_⟩
    intro a ha
    rw [←hA] at ha
    exact grow k (hx.2 a ha)
  · refine ⟨hpos ▸ grow k hx.1,?_⟩
    intro a ha
    by_cases he : a = x.2
    · exact he ▸ grow k hx.1
    · apply grow k (hx.2 a ?_)
      rw [hA] at ha
      simp only [Finset.mem_symmDiff,Finset.mem_singleton] at ha ⊢
      tauto

private theorem walk_progress {A : Type} {G : SimpleGraph A} (S : ℕ → Set A)
    (move : ∀ k {a b}, a ∈ S k → G.Adj a b → b ∈ S (k+1)) {x y} (w : G.Walk x y) :
    ∀ k, x ∈ S k → y ∈ S (k+w.length) := by
  induction w with
  | nil => simp
  | @cons x a y edge tail ih =>
    intro k hx
    simpa only [Walk.length_cons, Nat.add_assoc, Nat.add_comm 1] using ih (k+1) (move k hx edge)

private def outerRegion (x : OuterState) (r : ℕ) : Set OuterState :=
  lampRegion x.1 (lampRegion x.2.1 (window x.2.2 r))

private theorem outerRegion_mono (x : OuterState) {k r : ℕ} (h : k ≤ r) :
    outerRegion x k ⊆ outerRegion x r :=
  lampRegion_mono _ (lampRegion_mono _ (window_mono _ h))

private theorem outer_walk_region {x y : OuterState} (w : outerGraph.Walk x y) :
    y ∈ outerRegion x w.length := by
  let S := window x.2.2
  have grow (k : ℕ) : S k ⊆ S (k+1) := window_mono _ (Nat.le_succ _)
  have move := advance_lamp S grow (line_step x.2.2) x.2.1
  have grow' (k : ℕ) := lampRegion_mono x.2.1 (grow k)
  have move' := advance_lamp (fun k => lampRegion x.2.1 (S k)) grow' move x.1
  have center : x.2.2 ∈ S 0 := by change x.2.2-(0:ℕ) ≤ x.2.2 ∧ x.2.2 ≤ x.2.2+(0:ℕ); simp
  have start : x ∈ outerRegion x 0 := initial_mem_lampRegion _ (initial_mem_lampRegion _ center)
  have result := walk_progress (outerRegion x) move' w 0 start
  rw [Nat.zero_add] at result
  exact result

private theorem quotient_injOn_region (n : ℕ) (x : OuterState) :
    Set.InjOn (outerQuotient n) (outerRegion x (2^n)) :=
  lampMap_injOn x.1 (lampMap_injOn x.2.1 (cast_window_inj n x.2.2))

/-- The finite cyclic second lamplighter contracts globally and realizes all original
distances up to 2^n. Arbitrary initial lamps are allowed outside the coordinate window. -/
theorem checked : OMA.LamplighterCompression.LocalQuotientIsometry := by
  intro n x y
  change (finiteGraph n).dist (outerQuotient n x) (outerQuotient n y) ≤ outerGraph.dist x y ∧
    (outerGraph.dist x y ≤ 2^n →
      (finiteGraph n).dist (outerQuotient n x) (outerQuotient n y) = outerGraph.dist x y)
  let π := outerHom n
  obtain ⟨p,hp⟩ := outer_connected.exists_walk_length_eq_dist x y
  have upper : (finiteGraph n).dist (π x) (π y) ≤ outerGraph.dist x y := by
    calc
      _ ≤ (p.map π).length := SimpleGraph.dist_le _
      _ = _ := (p.length_map π).trans hp
  refine ⟨upper,fun hd => le_antisymm upper ?_⟩
  obtain ⟨q,hq⟩ := (p.map π).reachable.exists_walk_length_eq_dist
  obtain ⟨y',he,r,hr⟩ := lifts_walk (outer_liftsNeighbors n) q x rfl
  have ygood := outerRegion_mono x (hp.le.trans hd) (outer_walk_region p)
  have y'good := outerRegion_mono x (hr.le.trans (hq.le.trans (upper.trans hd))) (outer_walk_region r)
  have same : y' = y := quotient_injOn_region n x y'good ygood he
  subst y'
  exact (SimpleGraph.dist_le r).trans (hr.le.trans hq.le)

end OMA.LamplighterWindow

namespace OMA

open S_mo_326493 LamplighterCompression LamplighterWindow

namespace LamplighterDyadicBlocks

open scoped symmDiff

abbrev Label (n : ℕ) := Finset (Base n) × Fin (2 ^ (n + 3))

/-- Numbering the cycle from s puts the cursor into a contiguous interval of
length 2^k. The final interval ends at the chosen cut of the cycle. -/
def block (n : ℕ) (s : Base n) (k : Fin (n + 4)) (z : Base n) : Fin (2 ^ (n + 3)) :=
  ⟨(z - s).val / 2 ^ k.val, (Nat.div_le_self _ _).trans_lt (ZMod.val_lt _)⟩

/-- The position block and all lamps outside it are fixed on each cluster. -/
def key (n : ℕ) (s : Base n) (k : Fin (n + 4)) (x : FiniteInner n) : Label n :=
  (x.1.filter (fun z => block n s k z ≠ block n s k x.2), block n s k x.2)

theorem root_key (n : ℕ) (s : Base n) (x y : FiniteInner n) :
    key n s (Fin.last (n+3)) x = key n s (Fin.last (n+3)) y := by
  have hb (z : Base n) : block n s (Fin.last (n+3)) z = 0 := by
    apply Fin.ext
    exact Nat.div_eq_of_lt (ZMod.val_lt (z - s))
  simp [key, hb]

theorem key_toggled (n : ℕ) (s : Base n) (k : Fin (n + 4)) (A : Finset (Base n)) (z : Base n) :
    key n s k (A ∆ {z}, z) = key n s k (A, z) := by
  unfold key
  refine Prod.ext ?_ rfl
  apply Finset.ext
  intro y
  by_cases h : y = z
  · subst y
    simp
  · simp [Finset.mem_symmDiff, h]

theorem key_cursor_eq_of_block_eq (n : ℕ) (s : Base n) (k : Fin (n + 4))
    (A : Finset (Base n)) {x y : Base n} (h : block n s k x = block n s k y) :
    key n s k (A, x) = key n s k (A, y) := by simp only [key, h]

end LamplighterDyadicBlocks

namespace LamplighterClusterWalk

open scoped symmDiff

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
private theorem cursorRoute (p : ℕ → V) (next : ∀ i, G.Adj (p i) (p (i+1))) (i m : ℕ) :
    ∃ w : G.Walk (p i) (p (i+m)), w.length = m := by
  induction m with
  | zero => exact ⟨.nil, rfl⟩
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨w.concat (next (i+m)), by simp [hw]⟩

omit [DecidableEq V] in
private theorem cursorBetween (p : ℕ → V) (next : ∀ i, G.Adj (p i) (p (i+1)))
    {i j : ℕ} (h : i ≤ j) : ∃ w : G.Walk (p i) (p j), w.length = j-i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using cursorRoute p next i m

private theorem sweep (p : ℕ → V) (next : ∀ i, G.Adj (p i) (p (i+1)))
    (m : ℕ) (A S : Finset V) (allowed : ∀ v ∈ S, ∃ j ≤ m, p j = v) :
    ∃ w : (lampGraph G).Walk (A, p 0) (A ∆ S, p m), w.length ≤ m + S.card := by
  induction m generalizing S with
  | zero =>
    have all0 {v : V} (hv : v ∈ S) : v = p 0 := by
      obtain ⟨j, hj, hh⟩ := allowed v hv
      simpa [Nat.eq_zero_of_le_zero hj] using hh.symm
    by_cases h : p 0 ∈ S
    · have hs : S = {p 0} := by
        ext v
        exact ⟨fun hv => Finset.mem_singleton.mpr (all0 hv), fun hv => (Finset.mem_singleton.mp hv) ▸ h⟩
      subst S
      exact ⟨(toggleHere G A (p 0)).toWalk, by simp⟩
    · have hs : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => h (all0 hv ▸ hv)
      subst S
      have eq : A ∆ (∅ : Finset V) = A := symmDiff_bot A
      apply (congrArg (fun U : Finset V => ∃ w : (lampGraph G).Walk (A, p 0) (U, p 0),
        w.length ≤ 0 + (∅ : Finset V).card) eq).mpr
      exact ⟨.nil, by simp⟩
  | succ m ih =>
    let z := p (m+1)
    let R := S.erase z
    have hR : ∀ v ∈ R, ∃ j ≤ m, p j = v := by
      intro v hv
      obtain ⟨hne, old⟩ := Finset.mem_erase.mp hv
      obtain ⟨j, hj, hval⟩ := allowed v old
      suffices j ≠ m+1 from ⟨j, by omega, hval⟩
      rintro rfl
      exact hne hval.symm
    obtain ⟨w, hw⟩ := ih R hR
    have move : (lampGraph G).Adj (A ∆ R, p m) (A ∆ R, z) :=
      lamp_adj_iff.2 (Or.inl ⟨rfl, next m⟩)
    by_cases hz : z ∈ S
    · have htoggle : R ∆ {z} = S := by
        ext v
        by_cases hv : v=z
        · subst v; simp [R, Finset.mem_symmDiff, hz]
        · simp [R, Finset.mem_symmDiff, hv]
      have sw : (lampGraph G).Adj (A ∆ R, z) (A ∆ S, z) := by
        simpa only [symmDiff_assoc, htoggle] using toggleHere G (A ∆ R) z
      have hc : R.card + 1 = S.card := Finset.card_erase_add_one hz
      refine ⟨(w.concat move).concat sw, ?_⟩
      simp only [SimpleGraph.Walk.length_concat]
      omega
    · have he : R = S := Finset.erase_eq_of_notMem hz
      apply (congrArg (fun U : Finset V => ∃ v : (lampGraph G).Walk (A, p 0) (A ∆ U, p (m+1)),
        v.length ≤ m+1+U.card) he).mp
      refine ⟨w.concat move, ?_⟩
      simp only [SimpleGraph.Walk.length_concat]
      omega

private theorem distanceOnIntervalOrdered (p : ℕ → V) (next : ∀ i, G.Adj (p i) (p (i+1)))
    {m i j : ℕ} (hij : i ≤ j) (hjm : j ≤ m) (A B : Finset V)
    (allowed : ∀ v ∈ A ∆ B, ∃ k ≤ m, p k = v) :
    (lampGraph G).dist (A, p i) (B, p j) ≤ 2*m + (A ∆ B).card := by
  obtain ⟨l, hl⟩ := cursorBetween p next (Nat.zero_le i)
  obtain ⟨r, hr⟩ := cursorBetween p next hjm
  obtain ⟨l', hl'⟩ := liftCursorWalk A l.reverse
  obtain ⟨r', hr'⟩ := liftCursorWalk B r.reverse
  have hsweep : ∃ w : (lampGraph G).Walk (A, p 0) (B, p m), w.length ≤ m + (A ∆ B).card := by
    apply (congrArg (fun U : Finset V => ∃ w : (lampGraph G).Walk (A, p 0) (U, p m),
      w.length ≤ m+(A ∆ B).card) (symmDiff_symmDiff_cancel_left A B)).mp
    exact sweep p next m A (A ∆ B) allowed
  obtain ⟨w, hw⟩ := hsweep
  refine (SimpleGraph.dist_le ((l'.append w).append r')).trans ?_
  simp only [SimpleGraph.Walk.length_append, hl', hr', SimpleGraph.Walk.length_reverse, hl, hr,
    Nat.sub_zero]
  omega

/-- In an interval of m edges, at most 2m cursor moves suffice in addition
to a single toggle for each lamp that differs. -/
theorem distanceOnInterval (p : ℕ → V) (next : ∀ i, G.Adj (p i) (p (i+1)))
    {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (A B : Finset V)
    (allowed : ∀ v ∈ A ∆ B, ∃ k ≤ m, p k = v) :
    (lampGraph G).dist (A, p i) (B, p j) ≤ 2*m + (A ∆ B).card := by
  rcases le_total i j with h | h
  · exact distanceOnIntervalOrdered p next h hj A B allowed
  · rw [SimpleGraph.dist_comm, symmDiff_comm A B]
    exact distanceOnIntervalOrdered p next h hi B A (by simpa only [symmDiff_comm B A] using allowed)

end LamplighterClusterWalk

namespace LamplighterDyadicBlocks

open scoped symmDiff

theorem same_key_dist_le (n : ℕ) (s : Base n) (k : Fin (n+4)) (x y : FiniteInner n)
    (h : key n s k x = key n s k y) :
    (lampGraph (cyclicBaseGraph n)).dist x y ≤ 3 * 2^k.val := by
  obtain ⟨A,u⟩ := x
  obtain ⟨B,v⟩ := y
  let d := 2^k.val
  let q := (block n s k u).val
  let offset (t : Base n) := (t-s).val % d
  let path (i : ℕ) : Base n := s + ((q*d+i : ℕ) : Base n)
  have hd : 0 < d := pow_pos (by decide) _
  have same : block n s k u = block n s k v := congrArg Prod.snd h
  have outside : A.filter (fun t => block n s k t ≠ block n s k u) =
      B.filter (fun t => block n s k t ≠ block n s k u) := by
    have hout := congrArg Prod.fst h
    change A.filter _ = B.filter _ at hout
    simpa only [← same] using hout
  have covered {t : Base n} (ht : t ∈ A ∆ B) : block n s k t = block n s k u := by
    by_contra hne
    have hm : t ∈ A ↔ t ∈ B := by
      have transfer := Finset.ext_iff.mp outside t
      exact ⟨fun ha => (Finset.mem_filter.mp (transfer.mp (Finset.mem_filter.mpr ⟨ha,hne⟩))).1,
             fun hb => (Finset.mem_filter.mp (transfer.mpr (Finset.mem_filter.mpr ⟨hb,hne⟩))).1⟩
    rcases Finset.mem_symmDiff.mp ht with h | h
    · exact h.2 (hm.mp h.1)
    · exact h.2 (hm.mpr h.1)
  have within (t : Base n) : offset t < d := Nat.mod_lt _ hd
  have atOffset {t : Base n} (ht : block n s k t = block n s k u) : path (offset t) = t := by
    have hq : q = (t-s).val / d := congrArg Fin.val ht.symm
    have hval : q*d+offset t = (t-s).val := by
      simpa only [hq, offset, Nat.mul_comm q, Nat.mul_comm ((t-s).val / d) d] using
        Nat.div_add_mod (t-s).val d
    simp only [path, hval, ZMod.natCast_zmod_val]
    abel
  have next (i : ℕ) : (cyclicBaseGraph n).Adj (path i) (path (i+1)) := by
    have hn : Nontrivial (Base n) := ZMod.nontrivial_iff.mpr (ne_of_gt
      (Nat.one_lt_pow (by omega : n+3 ≠ 0) (by decide : 1 < 2)))
    have hs : path (i+1) = path i + 1 := by simp [path, Nat.cast_add, add_assoc]
    rw [hs]
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨by simp, Or.inl rfl⟩
  have allowed (t : Base n) (ht : t ∈ A ∆ B) : ∃ i ≤ d-1, path i = t :=
    ⟨offset t, by have := within t; omega, atOffset (covered ht)⟩
  have subset : A ∆ B ⊆ (Finset.range d).image path := by
    intro t ht
    exact Finset.mem_image.mpr ⟨offset t, Finset.mem_range.mpr (within t), atOffset (covered ht)⟩
  have count : (A ∆ B).card ≤ d :=
    (Finset.card_le_card subset).trans (Finset.card_image_le.trans (Finset.card_range d).le)
  have walk := LamplighterClusterWalk.distanceOnInterval path next
    (show offset u ≤ d-1 by have := within u; omega)
    (show offset v ≤ d-1 by have := within v; omega) A B allowed
  rw [atOffset (t := u) rfl, atOffset same.symm] at walk
  change (lampGraph (cyclicBaseGraph n)).dist (A,u) (B,v) ≤ 3*d
  omega

end LamplighterDyadicBlocks

namespace LamplighterDyadicBlocks

open scoped symmDiff

/-- A step crosses a shifted block boundary only when its endpoint has index
divisible by the block size. This includes the last-to-first edge of the cycle. -/
private theorem dvd_of_cross (n : ℕ) (s z : Base n) (k : Fin (n+4))
    (h : block n s k z ≠ block n s k (z+1)) : 2^k.val ∣ (z+1-s).val := by
  by_contra hn
  let d := 2^k.val
  let w := (z+1-s).val
  have hw : 0 < w := by
    by_contra! hzero
    have h0 : w=0 := by omega
    exact hn (show d ∣ w by rw [h0]; exact dvd_zero _)
  let t := w-1
  have ht : t+1=w := by dsimp [t]; omega
  have hN : t < 2^(n+3) := by
    have hmax : w < 2^(n+3) := ZMod.val_lt _
    omega
  have hcast : (t : Base n) + 1 = z+1-s := by
    rw [← Nat.cast_add_one, ht]
    exact ZMod.natCast_zmod_val _
  have he : z-s = (t : Base n) := calc
    z-s = (z+1-s)-1 := by abel
    _ = (t : Base n)+1-1 := congrArg (fun u : Base n => u-1) hcast.symm
    _ = _ := by abel
  have hval : (z-s).val = t := by rw [he, ZMod.val_natCast_of_lt hN]
  apply h
  apply Fin.ext
  change (z-s).val / d = w / d
  rw [hval, ← ht]
  exact (Nat.succ_div_of_not_dvd (show ¬ d ∣ t+1 by simpa only [ht] using hn)).symm

private theorem successor_separation (n : ℕ) (k : Fin (n+4)) (A : Finset (Base n)) (z : Base n) :
    2^k.val * ((Finset.univ : Finset (Base n)).filter
      (fun s => key n s k (A,z) ≠ key n s k (A,z+1))).card ≤ 2^(n+3) := by
  classical
  let d := 2^k.val
  let N := 2^(n+3)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdN : d ∣ N := pow_dvd_pow 2 (by have := k.isLt; omega)
  let bad := (Finset.univ : Finset (Base n)).filter (fun s => key n s k (A,z) ≠ key n s k (A,z+1))
  have hb (s : Base n) (hs : s ∈ bad) : d ∣ (z+1-s).val := by
    apply dvd_of_cross n s z k
    exact fun he => (Finset.mem_filter.mp hs).2 (key_cursor_eq_of_block_eq n s k A he)
  let idx (s : Base n) := (z+1-s).val / d
  have count : bad.card ≤ (Finset.range (N/d)).card := by
    apply Finset.card_le_card_of_injOn idx
    · intro s _
      apply Finset.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hd).2
      rw [Nat.div_mul_cancel hdN]
      exact ZMod.val_lt _
    · intro a ha b hb' hi
      have hv : (z+1-a).val = (z+1-b).val := calc
        _ = idx a * d := (Nat.div_mul_cancel (hb a ha)).symm
        _ = idx b * d := congrArg (fun t : ℕ => t*d) hi
        _ = _ := Nat.div_mul_cancel (hb b hb')
      have he := ZMod.val_injective _ hv
      calc
        a = (z+1) - (z+1-a) := by abel
        _ = (z+1) - (z+1-b) := congrArg (fun t : Base n => z+1-t) he
        _ = b := by abel
  change d * bad.card ≤ N
  rw [Finset.card_range] at count
  exact (Nat.mul_le_mul_left d count).trans (Nat.mul_div_cancel' hdN).le

/-- At most one shift per block length separates an inner edge. -/
theorem separated_shifts (n : ℕ) (k : Fin (n+4)) {x y : FiniteInner n}
    (h : (lampGraph (cyclicBaseGraph n)).Adj x y) :
    2^k.val * ((Finset.univ : Finset (Base n)).filter
      (fun s => key n s k x ≠ key n s k y)).card ≤ 2^(n+3) := by
  classical
  obtain ⟨A,u⟩ := x
  obtain ⟨B,v⟩ := y
  rcases lamp_adj_iff.mp h with ⟨hA,hv⟩ | ⟨hu,hB⟩
  · change A=B at hA
    subst B
    rcases (SimpleGraph.fromRel_adj _ _ _).mp hv with ⟨_, h | h⟩
    · change v=u+1 at h
      subst v
      exact successor_separation n k A u
    · change u=v+1 at h
      subst u
      simpa only [ne_comm] using successor_separation n k A v
  · change u=v at hu
    subst v
    change B=A ∆ {u} at hB
    subst B
    simp [key_toggled]

end LamplighterDyadicBlocks

namespace LamplighterTour

open SimpleGraph
open scoped symmDiff

variable {X : Type} [DecidableEq X] {G : SimpleGraph X}

theorem insert_detour {x y a z : X} (p : G.Walk x y) (ha : a ∈ p.support) (w : G.Walk a z) :
    ∃ q : G.Walk x y, q.length = p.length+2*w.length ∧
      z ∈ q.support ∧ ∀ v ∈ p.support, v ∈ q.support := by
  let left := p.takeUntil a ha
  let right := p.dropUntil a ha
  have split : left.append right = p := p.take_spec ha
  have size : left.length+right.length = p.length := by rw [←Walk.length_append,split]
  let middle := w.append w.reverse
  refine ⟨left.append (middle.append right),?_,?_,?_⟩
  · simp only [Walk.length_append,middle,Walk.length_reverse]
    omega
  · exact (Walk.mem_support_append_iff ..).2 (Or.inr ((Walk.mem_support_append_iff ..).2
      (Or.inl ((Walk.mem_support_append_iff ..).2 (Or.inl w.end_mem_support)))))
  · intro v hv
    rw [←split,Walk.mem_support_append_iff] at hv
    rcases hv with h | h
    · exact (Walk.mem_support_append_iff ..).2 (Or.inl h)
    · exact (Walk.mem_support_append_iff ..).2 (Or.inr ((Walk.mem_support_append_iff ..).2 (Or.inr h)))

theorem switch_along {x y : X} (p : G.Walk x y) (A D : Finset X)
    (cover : ∀ z ∈ D, z ∈ p.support) :
    ∃ q : (lampGraph G).Walk (A,x) (A ∆ D,y), q.length ≤ p.length+D.card := by
  induction p generalizing A D with
  | @nil x =>
    by_cases hx : x ∈ D
    · have eq : D = {x} := by
        ext z
        exact ⟨fun h => Finset.mem_singleton.mpr (Walk.mem_support_nil_iff.mp (cover z h)),
          fun h => (Finset.mem_singleton.mp h) ▸ hx⟩
      subst D
      exact ⟨(toggleHere G A x).toWalk,by simp⟩
    · have eq : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
        hx ((Walk.mem_support_nil_iff.mp (cover z hz)) ▸ hz)
      subst D
      rw [show A ∆ (∅ : Finset X) = A from symmDiff_bot _]
      exact ⟨.nil,by simp⟩
  | @cons x b y edge tail ih =>
    have rest : ∀ z ∈ D.erase x, z ∈ tail.support := by
      intro z hz
      obtain ⟨hne,hD⟩ := Finset.mem_erase.mp hz
      exact (List.mem_cons.mp (cover z hD)).resolve_left hne
    by_cases hx : x ∈ D
    · let A' := A ∆ {x}
      have paths := ih A' (D.erase x) rest
      have join : A' ∆ (D.erase x) = A ∆ D := by
        change _ ∆ _ ∆ _ = _
        rw [symmDiff_assoc,Finset.symmDiff_eq_union (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x D)),
          Finset.singleton_union,Finset.insert_erase hx]
      rw [join] at paths
      obtain ⟨q,hq⟩ := paths
      have step : (lampGraph G).Adj (A',x) (A',b) := lamp_adj_iff.mpr (Or.inl ⟨rfl,edge⟩)
      refine ⟨.cons (toggleHere G A x) (.cons step q),?_⟩
      have size := Finset.card_erase_add_one hx
      simp only [Walk.length_cons]
      omega
    · rw [Finset.erase_eq_of_notMem hx] at rest
      obtain ⟨q,hq⟩ := ih A D rest
      have step : (lampGraph G).Adj (A,x) (A,b) := lamp_adj_iff.mpr (Or.inl ⟨rfl,edge⟩)
      exact ⟨.cons step q,by simp only [Walk.length_cons]; omega⟩

end LamplighterTour

namespace LamplighterTour

open SimpleGraph
open scoped BigOperators symmDiff

variable {X L : Type} [DecidableEq X] [DecidableEq L]

def labelsAway (key : X → L) (x : X) (S : Finset X) := (S.image key).erase (key x)

def budget {m : ℕ} (key : Fin (m+1) → X → L) (x : X) (S : Finset X) : ℕ :=
  S.card + ∑ k, 2^k.val * (labelsAway (key k) x S).card

private def extra {m : ℕ} (key : Fin (m+1) → X → L) (x z : X) (S : Finset X) : ℕ :=
  1 + ∑ k, 2^k.val * (if key k z ∈ (insert x S).image (key k) then 0 else 1)

private theorem occupied_insert (key : X → L) (x z : X) (S : Finset X) :
    (labelsAway key x (insert z S)).card = (labelsAway key x S).card +
      (if key z ∈ (insert x S).image key then 0 else 1) := by
  by_cases h : key z = key x
  · simp [labelsAway,h]
  · by_cases old : key z ∈ S.image key
    · simp [labelsAway,Finset.image_insert,Finset.insert_eq_of_mem old,old,h]
    · have missing : key z ∉ (S.image key).erase (key x) := fun e => old (Finset.mem_of_mem_erase e)
      simp [labelsAway,Finset.image_insert,h,old,Finset.erase_insert_of_ne h,Finset.card_insert_of_notMem missing]

private theorem budget_insert {m : ℕ} (key : Fin (m+1) → X → L) (x z : X) (S : Finset X)
    (hz : z ∉ S) : budget key x (insert z S) = budget key x S + extra key x z S := by
  simp only [budget,extra,Finset.card_insert_of_notMem hz,occupied_insert,Nat.mul_add,Finset.sum_add_distrib]
  omega

private theorem nearby {G : SimpleGraph X} {m : ℕ} (key : Fin (m+1) → X → L)
    (diam : ∀ k a b, key k a = key k b → G.dist a b ≤ 3*2^k.val)
    (top : ∀ a b, key (Fin.last m) a = key (Fin.last m) b) (x z : X) (S : Finset X) :
    ∃ a ∈ insert x S, G.dist a z ≤ 6 * extra key x z S := by
  let R := insert x S
  let charge (k : Fin (m+1)) := 2^k.val * (if key k z ∈ R.image (key k) then 0 else 1)
  have basecost : 1 ≤ extra key x z S := by simp only [extra]; omega
  have stage (t : ℕ) : ∀ ht : t ≤ m,
      key ⟨t,by omega⟩ z ∈ R.image (key ⟨t,by omega⟩) →
        ∃ a ∈ R, G.dist a z ≤ 6 * extra key x z S := by
    induction t with
    | zero =>
      intro ht seen
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp seen
      have d := diam ⟨0,by omega⟩ a z he
      norm_num at d
      exact ⟨a,ha,by omega⟩
    | succ t ih =>
      intro ht seen
      let k : Fin (m+1) := ⟨t,by omega⟩
      by_cases prev : key k z ∈ R.image (key k)
      · exact ih (by omega) prev
      · obtain ⟨a,ha,he⟩ := Finset.mem_image.mp seen
        have d := diam ⟨t+1,by omega⟩ a z he
        change G.dist a z ≤ 3 * 2^(t+1) at d
        rw [pow_succ] at d
        have charged : 2^t ≤ ∑ i, charge i := by
          have h := Finset.single_le_sum (s := Finset.univ) (f := charge)
            (fun i _ => Nat.zero_le (charge i)) (Finset.mem_univ k)
          simpa only [charge,if_neg prev,mul_one] using h
        have total : extra key x z S = 1 + ∑ i, charge i := rfl
        exact ⟨a,ha,by omega⟩
  exact stage m (le_refl _) (Finset.mem_image.mpr ⟨x,Finset.mem_insert_self _ _,top x z⟩)

theorem closed_cluster_tour {G : SimpleGraph X} (conn : G.Connected) {m : ℕ}
    (key : Fin (m+1) → X → L)
    (diam : ∀ k a b, key k a = key k b → G.dist a b ≤ 3*2^k.val)
    (top : ∀ a b, key (Fin.last m) a = key (Fin.last m) b) (x : X) (S : Finset X) :
    ∃ w : G.Walk x x, w.length ≤ 12*budget key x S ∧ ∀ z ∈ S, z ∈ w.support := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.nil,by simp [budget,labelsAway],by simp⟩
  | @insert z S hz ih =>
    obtain ⟨p,hp,cover⟩ := ih
    obtain ⟨a,ha,small⟩ := nearby key diam top x z S
    have visited : a ∈ p.support := by
      rcases Finset.mem_insert.mp ha with rfl | h
      · exact p.start_mem_support
      · exact cover a h
    obtain ⟨w,hw⟩ := conn.exists_walk_length_eq_dist a z
    obtain ⟨q,hq,hasz,kept⟩ := insert_detour p visited w
    refine ⟨q,?_,?_⟩
    · rw [budget_insert _ _ _ _ hz,hq,hw]
      omega
    · intro b hb
      exact (Finset.mem_insert.mp hb).elim (fun e => e ▸ hasz) (fun h => kept _ (cover _ h))

end LamplighterTour

namespace LamplighterSignature

open SimpleGraph LamplighterTour
open scoped symmDiff BigOperators

variable {X L : Type} [DecidableEq X] [DecidableEq L] [Fintype L]

def signature (key : X → L) (b : L) (u : Finset X × X) : Finset X ⊕ Finset X :=
  if key u.2 = b then Sum.inl (u.1.filter fun z => key z ≠ b)
  else Sum.inr (u.1.filter fun z => key z = b)

def changed (key : X → L) (u v : Finset X × X) : Finset L :=
  Finset.univ.filter fun b => signature key b u ≠ signature key b v

theorem mem_changed (key : X → L) (b : L) (u v : Finset X × X) :
    b ∈ changed key u v ↔ signature key b u ≠ signature key b v := by simp [changed]

theorem changed_triangle (key : X → L) (u v w : Finset X × X) :
    (changed key u w).card ≤ (changed key u v).card + (changed key v w).card := by
  have sub : changed key u w ⊆ changed key u v ∪ changed key v w := by
    intro b hb
    simp only [mem_changed,Finset.mem_union] at hb ⊢
    by_cases h : signature key b u = signature key b v
    · exact Or.inr (fun e => hb (h.trans e))
    · exact Or.inl h
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

theorem changed_move (key : X → L) (A : Finset X) (x y : X) :
    (changed key (A,x) (A,y)).card ≤ (if key x=key y then 0 else 2) := by
  by_cases h : key x=key y
  · have empty : changed key (A,x) (A,y) = ∅ := by
      ext b
      simp [mem_changed,signature,h]
    simp [h,empty]
  · rw [if_neg h]
    have sub : changed key (A,x) (A,y) ⊆ {key x,key y} := by
      intro b hb
      by_contra bad
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at bad
      have eq : signature key b (A,x) = signature key b (A,y) := by
        simp [signature,Ne.symm bad.1,Ne.symm bad.2]
      exact (mem_changed _ _ _ _).1 hb eq
    exact (Finset.card_le_card sub).trans (by simp [h])

private theorem filter_toggle {P : X → Prop} [DecidablePred P] (A : Finset X) (x : X)
    (hx : ¬ P x) : (A ∆ {x}).filter P = A.filter P := by
  ext v
  by_cases h : v=x
  · subst v; simp [hx]
  · simp [Finset.mem_symmDiff,h]

theorem changed_toggle (key : X → L) (A : Finset X) (x : X) :
    changed key (A,x) (A ∆ {x},x) = ∅ := by
  ext b
  by_cases h : key x=b
  · simp [mem_changed,signature,h,filter_toggle (P := fun a => key a ≠ b) A x (fun nh => nh h)]
  · simp [mem_changed,signature,h,filter_toggle (P := fun a => key a = b) A x h]

theorem occupied_subset_changed (key : X → L) (u v : Finset X × X) :
    labelsAway key u.2 (insert v.2 (u.1 ∆ v.1)) ⊆ changed key u v := by
  intro b hb
  obtain ⟨bn,bc⟩ := Finset.mem_erase.mp hb
  have left : key u.2 ≠ b := bn.symm
  apply (mem_changed _ _ _ _).2
  by_cases right : key v.2=b
  · simp [signature,left,right]
  · obtain ⟨z,hz,he⟩ := Finset.mem_image.mp bc
    have hd : z ∈ u.1 ∆ v.1 := (Finset.mem_insert.mp hz).resolve_left (fun h => right (h ▸ he))
    have neq : (u.1.filter fun t => key t=b) ≠ v.1.filter fun t => key t=b := by
      intro eq
      have h := Finset.ext_iff.mp eq z
      simp only [Finset.mem_filter,he,and_true] at h
      rcases Finset.mem_symmDiff.mp hd with ⟨a,b⟩ | ⟨a,b⟩
      · exact b (h.1 a)
      · exact b (h.2 a)
    simp [signature,left,right,neq]

def lampCharge (u v : Finset X × X) : ℕ :=
  (u.1 ∆ v.1).card + (if u=v then 0 else 1)

theorem tour_le_cuts {G : SimpleGraph X} (conn : G.Connected) {m : ℕ}
    (key : Fin (m+1) → X → L)
    (diam : ∀ k a b, key k a = key k b → G.dist a b ≤ 3*2^k.val)
    (top : ∀ a b, key (Fin.last m) a = key (Fin.last m) b) (u v : Finset X × X) :
    (lampGraph G).dist u v ≤ 25*(lampCharge u v+∑ k, 2^k.val*(changed (key k) u v).card) := by
  by_cases eq : u=v
  · subst v; simp
  let D := u.1 ∆ v.1
  let S := insert v.2 D
  obtain ⟨w,hw,cover⟩ := closed_cluster_tour conn key diam top u.2 S
  have hy : v.2 ∈ w.support := cover _ (Finset.mem_insert_self _ _)
  let last := w.takeUntil v.2 hy
  let rest := w.dropUntil v.2 hy
  have size : last.length+rest.length=w.length := by
    rw [←Walk.length_append]; exact congrArg Walk.length (w.take_spec hy)
  have all (z) (hz : z ∈ D) : z ∈ (w.append last).support :=
    (Walk.mem_support_append_iff ..).2 (Or.inl (cover _ (Finset.mem_insert_of_mem hz)))
  have plan := switch_along (w.append last) u.1 D all
  have endEq : (u.1 ∆ D,v.2)=v := Prod.ext (symmDiff_symmDiff_cancel_left _ _) rfl
  rw [endEq] at plan
  obtain ⟨path,length_bound⟩ := plan
  have lower := SimpleGraph.dist_le path
  have first : S.card ≤ D.card+1 := Finset.card_insert_le _ _
  have weights := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    Nat.mul_le_mul_left (2^k.val) (Finset.card_le_card (occupied_subset_changed (key k) u v)))
  change (∑ k,2^k.val*(labelsAway (key k) u.2 S).card) ≤
    ∑ k,2^k.val*(changed (key k) u v).card at weights
  change w.length ≤ 12*(S.card+∑ k,2^k.val*(labelsAway (key k) u.2 S).card) at hw
  change (lampGraph G).dist u v ≤ path.length at lower
  rw [Walk.length_append] at length_bound
  simp only [lampCharge,if_neg eq]
  change (lampGraph G).dist u v ≤ 25*(D.card+1+_)
  omega

end LamplighterSignature

namespace LamplighterCutBounds

open SimpleGraph LamplighterSignature
open scoped symmDiff BigOperators

variable {X L S : Type} [DecidableEq X] [DecidableEq L] [Fintype L] [Fintype S] {m : ℕ}

def energy (key : S → Fin (m+1) → X → L) (u v : Finset X × X) : ℕ :=
  Fintype.card S * lampCharge u v +
    ∑ s, ∑ k, 2^k.val * (changed (key s k) u v).card

private theorem lampCharge_triangle (u v w : Finset X × X) :
    lampCharge u w ≤ lampCharge u v + lampCharge v w := by
  have sub : u.1 ∆ w.1 ⊆ (u.1 ∆ v.1) ∪ (v.1 ∆ w.1) := by
    intro x hx
    simp only [Finset.mem_symmDiff,Finset.mem_union] at hx ⊢
    by_cases x ∈ v.1 <;> tauto
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  unfold lampCharge
  by_cases h : u=v <;> by_cases j : v=w <;> by_cases k : u=w <;> simp [h,j,k] at *
  all_goals omega

theorem energy_triangle (key : S → Fin (m+1) → X → L) (u v w : Finset X × X) :
    energy key u w ≤ energy key u v + energy key v w := by
  have lamps := Nat.mul_le_mul_left (Fintype.card S) (lampCharge_triangle u v w)
  have cuts := Finset.sum_le_sum (s := Finset.univ) (fun s _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
      Nat.mul_le_mul_left (2^k.val) (changed_triangle (key s k) u v w)))
  simp only [Nat.mul_add,Finset.sum_add_distrib] at lamps cuts
  unfold energy
  omega

theorem energy_lower {G : SimpleGraph X} (conn : G.Connected)
    (key : S → Fin (m+1) → X → L)
    (diam : ∀ s k a b, key s k a = key s k b → G.dist a b ≤ 3*2^k.val)
    (top : ∀ s a b, key s (Fin.last m) a = key s (Fin.last m) b) (u v : Finset X × X) :
    Fintype.card S * (lampGraph G).dist u v ≤ 25*energy key u v := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun s _ =>
    tour_le_cuts conn (key s) (diam s) (top s) u v)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.cast_id] at h
  exact h

theorem sum_false_weight {J : Type} [Fintype J] (P : J → Prop) [DecidablePred P] (d : ℕ) :
    (∑ i, if P i then 0 else d) = (Finset.univ.filter (fun i => ¬ P i)).card*d := by
  simp [Finset.sum_ite]

private theorem move_scale {G : SimpleGraph X} (key : S → Fin (m+1) → X → L)
    (sep : ∀ k {x y}, G.Adj x y →
      2^k.val*(Finset.univ.filter (fun s => key s k x ≠ key s k y)).card ≤ Fintype.card S)
    (A : Finset X) (k : Fin (m+1)) {x y : X} (edge : G.Adj x y) :
    (∑ s, 2^k.val*(changed (key s k) (A,x) (A,y)).card) ≤ 2*Fintype.card S := by
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun s _ =>
    Nat.mul_le_mul_left (2^k.val) (changed_move (key s k) A x y))
  have count : (∑ s, 2^k.val*(if key s k x=key s k y then 0 else 2)) =
      2^k.val*((Finset.univ.filter (fun s => key s k x ≠ key s k y)).card*2) := by
    rw [←Finset.mul_sum,sum_false_weight]
  rw [count] at upper
  have bound := Nat.mul_le_mul_left 2 (sep k edge)
  exact upper.trans (by simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using bound)

private theorem energy_edge {G : SimpleGraph X} (key : S → Fin (m+1) → X → L)
    (sep : ∀ k {x y}, G.Adj x y →
      2^k.val*(Finset.univ.filter (fun s => key s k x ≠ key s k y)).card ≤ Fintype.card S)
    {u v : Finset X × X} (edge : (lampGraph G).Adj u v) :
    energy key u v ≤ (2*(m+1)+2)*Fintype.card S := by
  obtain ⟨A,x⟩ := u
  obtain ⟨B,y⟩ := v
  rcases lamp_adj_iff.mp edge with ⟨eA,ex⟩ | ⟨ex,eA⟩
  · change A=B at eA
    subst B
    have lamps : lampCharge (A,x) (A,y) ≤ 1 := by simp [lampCharge,ex.ne]
    have cuts := Finset.sum_le_sum (s := Finset.univ) (fun k _ => move_scale key sep A k ex)
    rw [Finset.sum_comm] at cuts
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at cuts
    have l := Nat.mul_le_mul_left (Fintype.card S) lamps
    unfold energy
    calc
      _ ≤ Fintype.card S*1+(m+1)*(2*Fintype.card S) := add_le_add l cuts
      _ ≤ _ := by nlinarith [Nat.zero_le (Fintype.card S)]
  · change x=y at ex
    subst y
    change B=A ∆ {x} at eA
    subst B
    have lamps : lampCharge (A,x) (A ∆ {x},x) ≤ 2 := by
      unfold lampCharge
      simp only [symmDiff_symmDiff_cancel_left,Finset.card_singleton]
      split <;> decide
    have l := Nat.mul_le_mul_left (Fintype.card S) lamps
    simp only [energy,changed_toggle,Finset.card_empty,mul_zero,Finset.sum_const_zero,add_zero]
    exact l.trans (by nlinarith [Nat.zero_le (m*Fintype.card S)])

theorem energy_upper {G : SimpleGraph X} (conn : G.Connected)
    (key : S → Fin (m+1) → X → L)
    (sep : ∀ k {x y}, G.Adj x y →
      2^k.val*(Finset.univ.filter (fun s => key s k x ≠ key s k y)).card ≤ Fintype.card S)
    (u v : Finset X × X) :
    energy key u v ≤ ((2*(m+1)+2)*Fintype.card S)*(lampGraph G).dist u v := by
  let C := (2*(m+1)+2)*Fintype.card S
  have pathBound {a b : Finset X × X} (p : (lampGraph G).Walk a b) : energy key a b ≤ C*p.length := by
    induction p with
    | nil => simp [energy,lampCharge,changed]
    | @cons a z b h p ih =>
      calc
        _ ≤ energy key a z + energy key z b := energy_triangle key a z b
        _ ≤ C + C*p.length := add_le_add (energy_edge key sep h) ih
        _ = _ := by rw [Walk.length_cons]; ring
  obtain ⟨w,hw⟩ := (lampGraph_connected conn).exists_walk_length_eq_dist u v
  simpa only [hw] using pathBound w

end LamplighterCutBounds

namespace LamplighterHilbertCuts

open scoped lp InnerProductSpace BigOperators

/-- Each label occupies its own coordinate within the block for its test. -/
theorem weighted_discrete {X J L : Type} [Fintype J] [Finite L] [DecidableEq L]
    (label : J → X → L) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ F : X → ℓ²(ℕ, ℝ), ∀ x y,
      dist (F x) (F y) ^ 2 = ∑ j : J, (if label j x = label j y then 0 else w j) := by
  classical
  obtain ⟨code,hcode⟩ := exists_injective_nat (J × L)
  let a (j : J) := Real.sqrt (w j/2)
  let term (j : J) (x : X) : ℓ²(ℕ, ℝ) := lp.single 2 (code (j,label j x)) (a j)
  let F (x : X) := ∑ j, term j x
  have pair (i j : J) (x y : X) :
      ⟪term i x,term j y⟫_ℝ = if i=j then (if label i x=label i y then w i/2 else 0) else 0 := by
    rw [show ⟪term i x,term j y⟫_ℝ = ⟪a i,term j y (code (i,label i x))⟫_ℝ from
      lp.inner_single_left _ _ _]
    by_cases eq : i=j
    · subst j
      by_cases h : label i x = label i y
      · simp only [term,h,lp.single_apply_self,Real.inner_apply]
        simpa using (sq (a i)).symm.trans (Real.sq_sqrt (div_nonneg (hw i) (by norm_num : (0:ℝ) ≤ 2)))
      · have ne : code (i,label i x) ≠ code (i,label i y) := fun e => h (congrArg Prod.snd (hcode e))
        simp [term,Pi.single_eq_of_ne ne,h]
    · have ne : code (i,label i x) ≠ code (j,label j y) := fun e => eq (congrArg Prod.fst (hcode e))
      simp [term,Pi.single_eq_of_ne ne,eq]
  have inner (x y : X) :
      ⟪F x,F y⟫_ℝ = ∑ i, (if label i x=label i y then w i/2 else 0) := by
    simp only [F,sum_inner,inner_sum,pair]
    simp
  refine ⟨F,fun x y => ?_⟩
  rw [dist_eq_norm,←real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    inner,inner,inner,inner]
  simp only [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : label i x=label i y <;> simp [h,eq_comm (a := label i y) (b := label i x)]

end LamplighterHilbertCuts

namespace LamplighterCutEmbedding

open LamplighterSignature LamplighterCutBounds LamplighterHilbertCuts
open scoped BigOperators symmDiff lp

variable {X L S : Type} [DecidableEq X] [Fintype X] [DecidableEq L] [Fintype L] [Fintype S] {m : ℕ}

private abbrev Test (X L S : Type) (m : ℕ) := X ⊕ (Unit ⊕ (S × Fin (m+1) × L))
private abbrev Output (X : Type) := Bool ⊕ ((Finset X × X) ⊕ (Finset X ⊕ Finset X))

private def code (key : S → Fin (m+1) → X → L) : Test X L S m → (Finset X × X) → Output X
  | .inl a, u => .inl (decide (a ∈ u.1))
  | .inr (.inl _), u => .inr (.inl u)
  | .inr (.inr (s,k,b)), u => .inr (.inr (signature (key s k) b u))

private def weight : Test X L S m → ℕ
  | .inl _ => Fintype.card S
  | .inr (.inl _) => Fintype.card S
  | .inr (.inr (_,k,_)) => 2^k.val

private theorem code_energy (key : S → Fin (m+1) → X → L) (u v : Finset X × X) :
    (∑ i : Test X L S m, if code key i u=code key i v then 0 else weight i) = energy key u v := by
  classical
  have flags : Finset.univ.filter (fun z : X => decide (z ∈ u.1) ≠ decide (z ∈ v.1)) = u.1 ∆ v.1 := by
    ext z
    by_cases a : z ∈ u.1 <;> by_cases b : z ∈ v.1 <;> simp [Finset.mem_symmDiff,a,b]
  have bits : (∑ z : X, if decide (z ∈ u.1) = decide (z ∈ v.1) then 0 else Fintype.card S) =
      Fintype.card S*(u.1 ∆ v.1).card := by rw [sum_false_weight,flags,Nat.mul_comm]
  have cuts (s : S) (k : Fin (m+1)) :
      (∑ b : L, if signature (key s k) b u = signature (key s k) b v then 0 else 2^k.val) =
        2^k.val*(changed (key s k) u v).card := by rw [sum_false_weight,changed,Nat.mul_comm]
  simp only [Test,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_unique,code,weight,
    Sum.inl.injEq,Sum.inr.injEq,bits,cuts,energy,lampCharge,Nat.mul_add]
  by_cases e : u=v <;> simp [e]
  all_goals omega

theorem embedding (key : S → Fin (m+1) → X → L) :
    ∃ F : (Finset X × X) → ℓ²(ℕ, ℝ), ∀ u v,
      dist (F u) (F v)^2 = (energy key u v : ℝ) := by
  classical
  obtain ⟨F,hF⟩ := weighted_discrete (code key) (fun i => (weight i : ℝ)) (fun _ => Nat.cast_nonneg _)
  refine ⟨F,fun u v => (hF u v).trans ?_⟩
  rw [←code_energy,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : code key i u=code key i v <;> simp [e]

end LamplighterCutEmbedding

namespace LamplighterFiniteEmbedding

open SimpleGraph
open LamplighterCutBounds LamplighterCutEmbedding
open LamplighterDyadicBlocks
open scoped lp BigOperators

private theorem scale_factor (a : ℝ) (ha : 0 < a) (ha' : a < 1) (n : ℕ) :
    (2*(n:ℝ)+10)*((1-a)/50*a^n) ≤ 1/5 := by
  have sum (k : ℕ) : ((k:ℝ)+1)*(1-a)*a^k ≤ 1-a^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := mul_le_mul_of_nonneg_right ih ha.le
      have hk : a^(k+1) ≤ 1 := pow_le_one₀ ha.le ha'.le
      have h₂ := mul_le_mul_of_nonneg_left hk (by linarith : 0 ≤ 1-a)
      push_cast
      rw [pow_succ a (k+1)]
      rw [pow_succ a k] at h₁ h₂ ⊢
      nlinarith only [h₁,h₂]
  have bound := sum n
  have hN := Nat.cast_nonneg (α := ℝ) n
  have hs : 0 ≤ (1-a)*a^n := mul_nonneg (by linarith) (pow_nonneg ha.le n)
  have cmp := mul_le_mul_of_nonneg_right (show 2*(n:ℝ)+10 ≤ 10*((n:ℝ)+1) by linarith) hs
  nlinarith only [bound,cmp,pow_nonneg ha.le (n+1)]

private theorem inner_finite_connected (n : ℕ) : (lampGraph (cyclicBaseGraph n)).Connected := by
  apply lampGraph_connected
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨(lineHom n) 0,?_⟩
  intro z
  obtain ⟨v,hv⟩ := ZMod.intCast_surjective z
  obtain ⟨w⟩ := line_connected 0 v
  rw [←hv]
  exact (w.map (lineHom n)).reachable

/-- The precise two geometric inputs on the finite inner graph give the finite Hilbert bounds. -/
theorem bounds_of_blocks
    (diam : ∀ n s k x y, key n s k x = key n s k y →
      (lampGraph (cyclicBaseGraph n)).dist x y ≤ 3*2^k.val)
    (sep : ∀ n k {x y}, (lampGraph (cyclicBaseGraph n)).Adj x y →
      2^k.val*(Finset.univ.filter (fun s => key n s k x ≠ key n s k y)).card ≤ 2^(n+3)) :
    FiniteHilbertBounds := by
  intro a ha ha'
  refine ⟨(1-a)/50,by positivity,fun n => ?_⟩
  let N := (Fintype.card (Base n) : ℝ)
  let B := 2*(n:ℝ)+10
  have hN : 0 < N := by
    change (0:ℝ) < Fintype.card (Base n)
    rw [ZMod.card]
    positivity
  have hB : 1 ≤ B := by dsimp [B]; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have denom : 0 < B*Real.sqrt N := mul_pos hBpos (Real.sqrt_pos.2 hN)
  have conn := inner_finite_connected n
  have sep' (k : Fin (n+4)) {x y : FiniteInner n} (h : (lampGraph (cyclicBaseGraph n)).Adj x y) :
      2^k.val*(Finset.univ.filter (fun s => key n s k x ≠ key n s k y)).card ≤ Fintype.card (Base n) := by
    rw [ZMod.card]; exact sep n k h
  obtain ⟨F,hF⟩ := embedding (key n)
  refine ⟨fun u => (B*Real.sqrt N)⁻¹ • F u,fun u v => ?_⟩
  let d := ((finiteGraph n).dist u v : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hsq := hF u v
  have lowNat := energy_lower conn (key n) (diam n) (root_key n) u v
  have highNat := energy_upper conn (key n) (fun k _ _ h => sep' k h) u v
  have low : N*d ≤ 25*dist (F u) (F v)^2 := by
    rw [hsq]
    dsimp only [N,d]
    exact_mod_cast lowNat
  have high : dist (F u) (F v)^2 ≤ (B*N)*d := by
    have hbcast : ((2*((n+3)+1)+2 : ℕ) : ℝ) = B := by dsimp [B]; push_cast; ring
    rw [hsq,←hbcast]
    dsimp only [N,d]
    exact_mod_cast highNat
  have small : Real.sqrt N*Real.sqrt d ≤ 5*dist (F u) (F v) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simpa only [mul_pow,Real.sq_sqrt hN.le,Real.sq_sqrt hd,show (5:ℝ)^2 = 25 by norm_num] using low
  have large : dist (F u) (F v) ≤ B*Real.sqrt N*Real.sqrt d := by
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hN.le,Real.sq_sqrt hd]
    have hsqB : B ≤ B^2 := by nlinarith only [mul_nonneg hBpos.le (sub_nonneg.mpr hB)]
    exact high.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqB hN.le) hd)
  change (1-a)/50*a^n*Real.sqrt d ≤ dist ((B*Real.sqrt N)⁻¹ • F u) ((B*Real.sqrt N)⁻¹ • F v) ∧
    dist ((B*Real.sqrt N)⁻¹ • F u) ((B*Real.sqrt N)⁻¹ • F v) ≤ Real.sqrt d
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr denom.le),←div_eq_inv_mul]
  refine ⟨(le_div_iff₀ denom).2 ?_,(div_le_iff₀ denom).2 ?_⟩
  · calc
      _ = (B*((1-a)/50*a^n))*(Real.sqrt N*Real.sqrt d) := by ring
      _ ≤ (1/5)*(Real.sqrt N*Real.sqrt d) :=
        mul_le_mul_of_nonneg_right (scale_factor a ha ha' n) (by positivity)
      _ ≤ _ := by linarith only [small]
  · simpa only [mul_comm (Real.sqrt d) (B*Real.sqrt N)] using large

end LamplighterFiniteEmbedding

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_326493.main :=
  OMA.LamplighterCompression.compression_of_finite_bounds OMA.LamplighterWindow.checked
    (OMA.LamplighterFiniteEmbedding.bounds_of_blocks
      OMA.LamplighterDyadicBlocks.same_key_dist_le OMA.LamplighterDyadicBlocks.separated_shifts)
