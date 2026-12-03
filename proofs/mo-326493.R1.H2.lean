import OMAReductions.R_mo_326493_R1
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

/-!
For each cyclic quotient, randomly shifted dyadic intervals partition the inner
lamplighter by its cursor block and its lamps outside that block. A walk inside
one block bounds its diameter. Counting shifts at block boundaries controls a
single edge. Weighted differences of the resulting finite signatures embed in
real Hilbert space, and a tour through the differing lamps gives the lower bound.

Credit: @Dcz000
-/

namespace OMA

open S_mo_326493 R_mo_326493_R1

namespace LamplighterFiniteQuotients

/-- A cyclic base whose circumference is eight times the comparison radius. -/
abbrev Base (n : ℕ) := ZMod (2 ^ (n + 3))
abbrev FiniteInner (n : ℕ) := Finset (Base n) × Base n
abbrev FiniteOuter (n : ℕ) := Finset (FiniteInner n) × FiniteInner n
abbrev cyclicBaseGraph (n : ℕ) : SimpleGraph (Base n) :=
  SimpleGraph.fromRel fun i j => j = i + 1
abbrev finiteGraph (n : ℕ) : SimpleGraph (FiniteOuter n) :=
  lampGraph (lampGraph (cyclicBaseGraph n))

abbrev FiniteHilbertBounds := R_mo_326493_R1.H2

end LamplighterFiniteQuotients

namespace LamplighterQuotientProof

open SimpleGraph LamplighterFiniteQuotients
open scoped symmDiff

variable {A : Type} [DecidableEq A]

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

end LamplighterQuotientProof

namespace LamplighterDyadicBlocks

open LamplighterFiniteQuotients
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

open LamplighterQuotientProof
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

open LamplighterFiniteQuotients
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

open LamplighterFiniteQuotients LamplighterQuotientProof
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

open SimpleGraph LamplighterQuotientProof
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

open SimpleGraph LamplighterQuotientProof LamplighterSignature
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

open SimpleGraph LamplighterFiniteQuotients
open LamplighterQuotientProof LamplighterCutBounds LamplighterCutEmbedding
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

/-- The precise two geometric inputs on the finite inner graph suffice for H2. -/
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

open OMA.LamplighterFiniteEmbedding OMA.LamplighterDyadicBlocks in
theorem OMA.solution : OMA.R_mo_326493_R1.H2 :=
  bounds_of_blocks same_key_dist_le separated_shifts
