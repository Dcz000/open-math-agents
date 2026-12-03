import OMAReductions.R_mo_326493_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity

/-! The parity pushforward contracts both lamplighter graph metrics. A lifted cyclic shortest walk stays in the same coordinate window as the original walk, where both parity layers are injective on the changes to their initial configurations. -/

-- Credit: @Dcz000

namespace OMA.LamplighterWindow

open OMA.S_mo_326493 OMA.R_mo_326493_R1 SimpleGraph
open scoped symmDiff

private abbrev outerGraph := lampGraph (lampGraph integerLine)

/-- A cyclic base whose circumference is eight times the comparison radius. -/
abbrev Base (n : ℕ) := ZMod (2 ^ (n + 3))
abbrev FiniteInner (n : ℕ) := Finset (Base n) × Base n
abbrev FiniteOuter (n : ℕ) := Finset (FiniteInner n) × FiniteInner n
abbrev cycleGraph (n : ℕ) : SimpleGraph (Base n) :=
  SimpleGraph.fromRel fun i j => j = i + 1
abbrev finiteGraph (n : ℕ) : SimpleGraph (FiniteOuter n) :=
  lampGraph (lampGraph (cycleGraph n))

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

private theorem cycle_succ (n : ℕ) (z : Base n) : (cycleGraph n).Adj z (z+1) := by
  have : Nontrivial (Base n) := ZMod.nontrivial_iff.mpr (ne_of_gt
    (Nat.one_lt_pow (by omega : n+3 ≠ 0) (by decide : 1 < 2)))
  exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨by simp,Or.inl rfl⟩

def lineHom (n : ℕ) : integerLine →g cycleGraph n where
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
theorem checked : OMA.R_mo_326493_R1.H1 := by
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

theorem OMA.solution : OMA.R_mo_326493_R1.H1 := OMA.LamplighterWindow.checked
