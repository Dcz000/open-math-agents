import OMAStatements.S_mo_513538
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Equiv.Finset
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Function
import Mathlib.Data.Finset.Powerset

/-!
# A universal homogeneous family of finite intersection-closed set systems

Enumerate requests by finite tables of ground points, members, anchors, and
point-map graphs. At stage n, decode the first coordinate of the natural-number
unpairing of n, so every request recurs arbitrarily late. For a compatible
request, keep the old anchor map and send each new point x beyond the old
ground to max(old ground)+1+x. Adjoin the images of the finite family and the
cap consisting of the old ground, the new ground, and n. For an incompatible
request, adjoin just the old ground together with n as a new cap.

An attached member meets the old ground in the image of its intersection with
the anchor. Consequently the new family is intersection-closed, and membership
of every subset of the old ground is unchanged. In the union every prescribed
finite extension is realized. Alternately extending local isomorphisms to
cover successive natural numbers in their domains and images gives a single
permutation of the underlying points.

The disjoint-block construction and back-and-forth argument were described
by Ajaypal260 in project note 610880. This proof uses one finite request at
each stage and includes the exact transition tables.

Source: https://mathoverflow.net/questions/513538
-/

-- Credit: @Dcz000

namespace OMA.FraisseFamily

open OMA.S_mo_513538 Set

structure Stage where
  ground : Finset ℕ
  data : Family ground

/-- Subsequent stages leave every principal family under the old ground intact. -/
def Extends (s t : Stage) : Prop :=
  s.ground ⊆ t.ground ∧ ∀ R : Finset ℕ, R ⊆ s.ground → (R ∈ s.data.members ↔ R ∈ t.data.members)

theorem Extends.refl (s : Stage) : Extends s s := ⟨fun _ h => h,fun _ _ => Iff.rfl⟩

theorem Extends.trans {r s t : Stage} (hrs : Extends r s) (hst : Extends s t) : Extends r t :=
  ⟨hrs.1.trans hst.1,fun R hR => (hrs.2 R hR).trans (hst.2 R (hR.trans hrs.1))⟩

private theorem image_eq_on {f g : ℕ → ℕ} {R S : Finset ℕ} (hR : R ⊆ S)
    (h : Set.EqOn f g (S : Set ℕ)) : R.image f = R.image g :=
  Finset.image_congr fun _ hmem => h (hR hmem)

def blockMap (D S : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x ∈ S then f x else D.sup id + 1 + x

def blockGround (D A S : Finset ℕ) (f : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  insert n (D ∪ A.image (blockMap D S f))

def blockMembers (D : Finset ℕ) (M : Finset (Finset ℕ)) (A S : Finset ℕ)
    (F : Family A) (f : ℕ → ℕ) (n : ℕ) : Finset (Finset ℕ) :=
  insert (blockGround D A S f n) (M ∪ F.members.image (fun T => T.image (blockMap D S f)))

/-- Extend a map on the anchor to a total injection, reserving all old points
for the given part of the embedding. -/
private theorem fresh_map {D S B : Finset ℕ} {f : ℕ → ℕ} (hB : B ⊆ D)
    (hf : Set.BijOn f (S : Set ℕ) (B : Set ℕ)) :
    ∃ g : ℕ ↪ ℕ, (g : ℕ → ℕ) = blockMap D S f ∧ Set.EqOn g f (S : Set ℕ) ∧ ∀ x, g x ∈ D ↔ x ∈ S := by
  classical
  let m := D.sup id + 1
  let g (x : ℕ) := if x ∈ S then f x else m + x
  have outside (x : ℕ) : m + x ∉ D := by
    intro hx
    have hle : m + x ≤ D.sup id := Finset.le_sup (f := id) hx
    omega
  have trace (x : ℕ) : g x ∈ D ↔ x ∈ S := by
    by_cases hx : x ∈ S
    · simpa [g, hx] using hB (hf.mapsTo hx)
    · simp [g,hx,outside]
  have inject : Function.Injective g := by
    intro x y h
    by_cases hx : x ∈ S
    · have hy := (trace y).mp (h ▸ (trace x).mpr hx)
      exact hf.injOn hx hy (by simpa [g,hx,hy] using h)
    · have hy : y ∉ S := fun hy => hx ((trace x).mp (h.symm ▸ (trace y).mpr hy))
      simpa [g,hx,hy] using h
  refine ⟨⟨g,inject⟩,rfl,?_,trace⟩
  intro x hx
  change g x = f x
  exact if_pos hx

theorem attach (s : Stage) (A : Finset ℕ) (F : Family A) (S : Finset ℕ) (hS : S ∈ F.members)
    (B : Finset ℕ) (hB : B ∈ s.data.members)
    (f : LocalIso (F.members : Set (Finset ℕ)) (s.data.members : Set (Finset ℕ)) S B)
    (n : ℕ) : ∃ t : Stage,
      t.ground = blockGround s.ground A S f.pointMap n ∧
      t.data.members = blockMembers s.ground s.data.members A S F f.pointMap n ∧
      Extends s t ∧ n ∈ t.ground ∧
      ∃ C ∈ t.data.members, ∃ g : LocalIso (F.members : Set (Finset ℕ)) (t.data.members : Set (Finset ℕ)) A C,
        Set.EqOn g.pointMap f.pointMap (S : Set ℕ) := by
  classical
  obtain ⟨g,exactMap,agrees,trace⟩ := fresh_map (s.data.subset_ground hB) f.bijOn
  let cap := insert n (s.ground ∪ A.image g)
  let pool := insert cap (s.data.members ∪ F.members.image (fun V => V.image g))
  have hmem (V : Finset ℕ) : V ∈ pool ↔ V = cap ∨ V ∈ s.data.members ∨ ∃ T ∈ F.members, T.image g = V := by
    simp only [pool,Finset.mem_insert,Finset.mem_union,Finset.mem_image]
  have oldcap : s.ground ⊆ cap := fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  have newcap : A.image g ⊆ cap := fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
  have fits (V : Finset ℕ) (hV : V ∈ pool) : V ⊆ cap := by
    rcases (hmem _).mp hV with rfl | hv | ⟨T,hT,rfl⟩
    · exact fun _ h => h
    · exact (s.data.subset_ground hv).trans oldcap
    · exact (Finset.image_mono g (F.subset_ground hT)).trans newcap
  have restrict (V : Finset ℕ) : V.image g ∩ s.ground = (V ∩ S).image g := by
    ext y
    simp only [Finset.mem_inter,Finset.mem_image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      exact ⟨x,⟨hx,(trace x).mp hy⟩,rfl⟩
    · rintro ⟨x,⟨hx,hs⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(trace x).mpr hs⟩
  have trace_mem (V : Finset ℕ) (hV : V ∈ F.members) : V.image g ∩ s.ground ∈ s.data.members := by
    rw [restrict, image_eq_on Finset.inter_subset_right agrees]
    exact (f.mem_iff _ Finset.inter_subset_right).mp (F.inter_mem hV hS)
  have mixed (U V : Finset ℕ) (hU : U ∈ s.data.members) (hV : V ∈ F.members) : U ∩ V.image g ∈ s.data.members := by
    have eq : U ∩ (V.image g ∩ s.ground) = U ∩ V.image g := by
      ext x
      simp only [Finset.mem_inter]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,s.data.subset_ground hU h.1⟩⟩
    exact eq ▸ s.data.inter_mem hU (trace_mem V hV)
  have closed (U V : Finset ℕ) (hU : U ∈ pool) (hV : V ∈ pool) : U ∩ V ∈ pool := by
    rcases (hmem _).mp hU with rfl | hu | ⟨T,hT,rfl⟩
    · rwa [Finset.inter_eq_right.mpr (fits _ hV)]
    · rcases (hmem _).mp hV with rfl | hv | ⟨T,hT,rfl⟩
      · rwa [Finset.inter_eq_left.mpr (fits _ hU)]
      · exact (hmem _).mpr (.inr (.inl (s.data.inter_mem hu hv)))
      · exact (hmem _).mpr (.inr (.inl (mixed U T hu hT)))
    · rcases (hmem _).mp hV with rfl | hv | ⟨Q,hQ,rfl⟩
      · rwa [Finset.inter_eq_left.mpr (fits _ hU)]
      · rw [Finset.inter_comm]
        exact (hmem _).mpr (.inr (.inl (mixed V T hv hT)))
      · exact (hmem _).mpr (.inr (.inr ⟨T ∩ Q,F.inter_mem hT hQ,Finset.image_inter T Q g.injective⟩))
  let t : Stage := ⟨cap,⟨pool,(hmem _).mpr (.inr (.inl s.data.empty_mem)),(hmem _).mpr (.inl rfl),fits _,closed _ _⟩⟩
  have grows : Extends s t := by
    refine ⟨oldcap,?_⟩
    intro R hR
    refine ⟨fun h => (hmem _).mpr (.inr (.inl h)),?_⟩
    intro h
    rcases (hmem _).mp h with rfl | h | ⟨V,hV,rfl⟩
    · exact (Finset.Subset.antisymm hR oldcap).symm ▸ s.data.ground_mem
    · exact h
    · simpa only [Finset.inter_eq_left.mpr hR] using trace_mem V hV
  have img (T : Finset ℕ) (hT : T ⊆ A) : T ∈ F.members ↔ T.image g ∈ pool := by
    refine ⟨fun h => (hmem _).mpr (.inr (.inr ⟨T,h,rfl⟩)),?_⟩
    intro h
    rcases (hmem _).mp h with hc | ho | ⟨Q,hQ,he⟩
    · have inc : A.image g ⊆ T.image g := hc ▸ newcap
      exact (Finset.Subset.antisymm hT ((Finset.image_subset_image_iff g.injective).mp inc)).symm ▸ F.ground_mem
    · have hTS : T ⊆ S := fun x hx => (trace x).mp (s.data.subset_ground ho (Finset.mem_image_of_mem g hx))
      apply (f.mem_iff _ hTS).mpr
      rwa [← image_eq_on hTS agrees]
    · exact (Finset.image_inj g.injective).mp he ▸ hQ
  let iso : LocalIso (F.members : Set (Finset ℕ)) (t.data.members : Set (Finset ℕ)) A (A.image g) :=
    ⟨g,by simpa only [Finset.coe_image] using g.injective.bijOn_image (s := (A : Set ℕ)),img⟩
  refine ⟨t,?_,?_,grows,Finset.mem_insert_self _ _,A.image g,(img A (fun _ h => h)).mp F.ground_mem,iso,agrees⟩
  · change insert n (s.ground ∪ A.image g) = _
    rw [exactMap]
    rfl
  · change insert (insert n (s.ground ∪ A.image g)) (s.data.members ∪ F.members.image (fun V => V.image g)) = _
    rw [exactMap]
    rfl

end OMA.FraisseFamily

namespace OMA.FraisseFamily

open Set OMA.S_mo_513538

/-- The data needed for a request form a countable type: the point map is
recorded only on its finite source anchor. -/
abbrev Request := Σ A : Finset ℕ, Family A × (Σ S : Finset ℕ, Finset ℕ × (S → ℕ))

private def initial : Stage :=
  ⟨∅,⟨{∅},by simp,by simp,by simp,by simp⟩⟩

private def enlarge (s : Stage) (n : ℕ) : Stage := by
  let D := insert n s.ground
  let M := insert D s.data.members
  have fits {R : Finset ℕ} (h : R ∈ M) : R ⊆ D := by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact fun _ hi => hi
    · exact (s.data.subset_ground h).trans (Finset.subset_insert _ _)
  refine ⟨D,⟨M,Finset.mem_insert_of_mem s.data.empty_mem,Finset.mem_insert_self _ _,fits,?_⟩⟩
  intro R T hr ht
  rcases Finset.mem_insert.mp hr with rfl | h
  · rwa [Finset.inter_eq_right.mpr (fits ht)]
  rcases Finset.mem_insert.mp ht with rfl | h'
  · rwa [Finset.inter_eq_left.mpr (fits hr)]
  exact Finset.mem_insert_of_mem (s.data.inter_mem h h')

private theorem enlarge_extends (s : Stage) (n : ℕ) : Extends s (enlarge s n) := by
  refine ⟨Finset.subset_insert _ _,fun R hr => ⟨Finset.mem_insert_of_mem,?_⟩⟩
  intro h
  rcases Finset.mem_insert.mp h with h | h
  · have sub : s.ground ⊆ R := h ▸ Finset.subset_insert _ _
    exact (Finset.Subset.antisymm hr sub).symm ▸ s.data.ground_mem
  · exact h

private def anchorMap {S : Finset ℕ} (map : S → ℕ) (x : ℕ) : ℕ := if h : x ∈ S then map ⟨x,h⟩ else 0

private theorem anchorMap_on {S : Finset ℕ} (map : S → ℕ) {x : ℕ} (h : x ∈ S) :
    anchorMap map x = map ⟨x,h⟩ := dif_pos h

private def Compatible {A S B : Finset ℕ} (F : Family A) (map : S → ℕ) (s : Stage) : Prop :=
  S ∈ F.members ∧ B ∈ s.data.members ∧ Set.BijOn (anchorMap map) (S : Set ℕ) (B : Set ℕ) ∧
    ∀ T ∈ S.powerset, (T ∈ F.members ↔ T.image (anchorMap map) ∈ s.data.members)

/-- The two finite tables that determine the next stage uniquely. The test
uses only the listed members, the finite point bijection and subsets of the anchor. -/
private noncomputable def tables (r : Request) (s : Stage) (n : ℕ) : Finset ℕ × Finset (Finset ℕ) := by
  classical
  obtain ⟨A,F,S,B,map⟩ := r
  exact if Compatible (B := B) F map s then
    (blockGround s.ground A S (anchorMap map) n,blockMembers s.ground s.data.members A S F (anchorMap map) n)
    else (insert n s.ground,insert (insert n s.ground) s.data.members)

private def Serves (r : Request) (s t : Stage) : Prop :=
  match r with
  | ⟨A,F,⟨S,B,map⟩⟩ =>
    S ∈ F.members → B ∈ s.data.members →
    ∀ f : LocalIso (F.members : Set (Finset ℕ)) (s.data.members : Set (Finset ℕ)) S B,
      (∀ x : S, f.pointMap x = map x) →
      ∃ C ∈ t.data.members, ∃ g : LocalIso (F.members : Set (Finset ℕ)) (t.data.members : Set (Finset ℕ)) A C,
        Set.EqOn g.pointMap f.pointMap (S : Set ℕ)

private theorem next_exists (r : Request) (s : Stage) (n : ℕ) :
    ∃ t : Stage, (t.ground,t.data.members) = tables r s n ∧ Extends s t ∧ n ∈ t.ground ∧ Serves r s t := by
  classical
  rcases r with ⟨A,F,S,B,map⟩
  by_cases h : Compatible (B := B) F map s
  · obtain ⟨hs,hb,hbij,hmem⟩ := h
    let f : LocalIso (F.members : Set (Finset ℕ)) (s.data.members : Set (Finset ℕ)) S B :=
      ⟨anchorMap map,hbij,fun T hT => hmem T (Finset.mem_powerset.mpr hT)⟩
    obtain ⟨t,ground,members,st,nt,C,hC,g,hg⟩ := attach s A F S hs B hb f n
    refine ⟨t,?_,st,nt,?_⟩
    · have ok : Compatible (B := B) F map s := ⟨hs,hb,hbij,hmem⟩
      simpa only [tables,if_pos ok] using Prod.ext ground members
    · intro _ _ f' hf'
      exact ⟨C,hC,g,fun x hx => (hg hx).trans ((anchorMap_on map hx).trans (hf' ⟨x,hx⟩).symm)⟩
  · refine ⟨enlarge s n,?_,enlarge_extends s n,Finset.mem_insert_self _ _,?_⟩
    · simp only [tables,if_neg h]; rfl
    · intro hs hb f hf
      exfalso
      apply h
      have eq : Set.EqOn f.pointMap (anchorMap map) (S : Set ℕ) := fun x hx => (hf ⟨x,hx⟩).trans (anchorMap_on map hx).symm
      refine ⟨hs,hb, f.bijOn.congr eq,?_⟩
      intro T ht
      have sub := Finset.mem_powerset.mp ht
      rw [← Finset.image_congr (eq.mono sub)]
      exact f.mem_iff T sub

private abbrev RawRequest := Finset ℕ × Finset (Finset ℕ) × Finset ℕ × Finset ℕ × Finset (ℕ × ℕ)

private def validFamily (A : Finset ℕ) (M : Finset (Finset ℕ)) : Prop :=
  ∅ ∈ M ∧ A ∈ M ∧ (∀ T ∈ M, T ⊆ A) ∧ ∀ T ∈ M, ∀ V ∈ M, T ∩ V ∈ M

private def readGraph (G : Finset (ℕ × ℕ)) (x : ℕ) := (G.filter fun z => z.1 = x).sup Prod.snd

private def defaultRequest : Request := ⟨initial.ground,initial.data,∅,∅,fun _ => 0⟩

private def fromRaw (r : RawRequest) : Request := by
  rcases r with ⟨A,M,S,B,G⟩
  letI : Decidable (validFamily A M) := by unfold validFamily; infer_instance
  exact if h : validFamily A M then
    ⟨A,⟨M,h.1,h.2.1,fun {T} hT => h.2.2.1 T hT,fun {T V} hT hV => h.2.2.2 T hT V hV⟩,
      S,B,fun x => readGraph G x⟩
    else defaultRequest

private theorem raw_surjective : Function.Surjective fromRaw := by
  rintro ⟨A,F,S,B,map⟩
  let G := S.attach.image (fun x => (x.val,map x))
  have unique (x : S) : G.filter (fun z => z.1 = x.val) = {(x.val,map x)} := by
    ext z
    simp only [G,Finset.mem_filter,Finset.mem_image,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨y,_,rfl⟩,hy⟩
      have : y = x := Subtype.ext hy
      subst y
      rfl
    · rintro rfl
      exact ⟨⟨x,Finset.mem_attach _ _,rfl⟩,rfl⟩
  have same : (fun x : S => readGraph G x) = map := by
    funext x
    simp [readGraph,unique]
  refine ⟨(A,F.members,S,B,G),?_⟩
  have valid : validFamily A F.members :=
    ⟨F.empty_mem,F.ground_mem,fun _ => F.subset_ground,fun _ h _ => F.inter_mem h⟩
  simp only [fromRaw,dif_pos valid,same]

private def schedule (n : ℕ) : Request :=
  fromRaw ((Encodable.decode (α := RawRequest) n.unpair.1).getD default)

private theorem fair (r : Request) (N : ℕ) : ∃ j ≥ N, schedule j = r := by
  obtain ⟨q,rfl⟩ := raw_surjective r
  exact ⟨Nat.pair (Encodable.encode q) N,Nat.right_le_pair _ _,by simp [schedule,Nat.unpair_pair]⟩

private noncomputable def stages : ℕ → Stage
  | 0 => initial
  | n + 1 => (next_exists (schedule n) (stages n) n).choose

private theorem step (n : ℕ) : Extends (stages n) (stages (n + 1)) ∧
    n ∈ (stages (n + 1)).ground ∧ Serves (schedule n) (stages n) (stages (n + 1)) :=
  (next_exists (schedule n) (stages n) n).choose_spec.2

private theorem step_tables (n : ℕ) : ((stages (n + 1)).ground,(stages (n + 1)).data.members) =
    tables (schedule n) (stages n) n := (next_exists (schedule n) (stages n) n).choose_spec.1

private theorem stage_le {m n : ℕ} (h : m ≤ n) : Extends (stages m) (stages n) := by
  induction n, h using Nat.le_induction with
  | base => exact Extends.refl _
  | succ n _ ih => exact ih.trans (step n).1

def limitFamily : Set (Finset ℕ) := {R | ∃ n : ℕ, R ∈ (stages n).data.members}

private theorem stable_at (n : ℕ) (R : Finset ℕ) (hR : R ⊆ (stages n).ground) :
    R ∈ limitFamily ↔ R ∈ (stages n).data.members := by
  refine ⟨?_,fun h => ⟨n,h⟩⟩
  rintro ⟨m,hm⟩
  have hmax := ((stage_le (Nat.le_max_left m n)).2 R ((stages m).data.subset_ground hm)).mp hm
  exact ((stage_le (Nat.le_max_right m n)).2 R hR).mpr hmax

theorem limit_empty : ∅ ∈ limitFamily := ⟨0,(stages 0).data.empty_mem⟩

theorem limit_inter (S : Finset ℕ) (hS : S ∈ limitFamily) (T : Finset ℕ) (hT : T ∈ limitFamily) :
    S ∩ T ∈ limitFamily := by
  obtain ⟨s,hs⟩ := hS
  obtain ⟨t,ht⟩ := hT
  let n := max s t
  have hs' := ((stage_le (Nat.le_max_left s t)).2 S ((stages s).data.subset_ground hs)).mp hs
  have ht' := ((stage_le (Nat.le_max_right s t)).2 T ((stages t).data.subset_ground ht)).mp ht
  exact ⟨n,(stages n).data.inter_mem hs' ht'⟩

theorem limit_caps (D : Finset ℕ) : ∃ C ∈ limitFamily, D ⊆ C := by
  let n := D.sup id + 1
  refine ⟨(stages n).ground,⟨n,(stages n).data.ground_mem⟩,?_⟩
  intro x hx
  have h : x + 1 ≤ n := Nat.succ_le_succ (Finset.le_sup (f := id) hx)
  exact (stage_le h).1 (step x).2.1

private theorem image_in_anchor {A B T : Finset ℕ} {p : ℕ → ℕ}
    (h : Set.MapsTo p (A : Set ℕ) (B : Set ℕ)) (sub : T ⊆ A) : T.image p ⊆ B := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact h (sub hx)

theorem limit_extension (A : Finset ℕ) (F : Family A) (S : Finset ℕ) (hS : S ∈ F.members)
    (B : Finset ℕ) (hB : B ∈ limitFamily)
    (f : LocalIso (F.members : Set (Finset ℕ)) limitFamily S B) :
    ∃ C ∈ limitFamily, ∃ g : LocalIso (F.members : Set (Finset ℕ)) limitFamily A C,
      Set.EqOn g.pointMap f.pointMap (S : Set ℕ) := by
  obtain ⟨m,hm⟩ := hB
  let req : Request := ⟨A,F,S,B,fun x : S => f.pointMap x⟩
  obtain ⟨j,hj,hr⟩ := fair req m
  have bj := ((stage_le hj).2 B ((stages m).data.subset_ground hm)).mp hm
  let f₀ : LocalIso (F.members : Set (Finset ℕ)) ((stages j).data.members : Set (Finset ℕ)) S B :=
    ⟨f.pointMap,f.bijOn,fun T hT => (f.mem_iff T hT).trans (stable_at j _
      ((image_in_anchor f.bijOn.mapsTo hT).trans ((stages j).data.subset_ground bj)))⟩
  have serves := (step j).2.2
  rw [hr] at serves
  obtain ⟨C,hC,g,hg⟩ := serves hS bj f₀ (fun _ => rfl)
  let g₀ : LocalIso (F.members : Set (Finset ℕ)) limitFamily A C :=
    ⟨g.pointMap,g.bijOn,fun T hT => (g.mem_iff T hT).trans (stable_at (j + 1) _
      ((image_in_anchor g.bijOn.mapsTo hT).trans ((stages (j + 1)).data.subset_ground hC))).symm⟩
  exact ⟨C,⟨j + 1,hC⟩,g₀,hg⟩

theorem limit_universal (A : Finset ℕ) (F : Family A) :
    ∃ B ∈ limitFamily, Nonempty (LocalIso (F.members : Set (Finset ℕ)) limitFamily A B) := by
  let f : LocalIso (F.members : Set (Finset ℕ)) limitFamily ∅ ∅ :=
    ⟨id,Set.bijOn_id _,by
      intro T ht
      have : T = ∅ := Finset.subset_empty.mp ht
      subst T
      simp only [Finset.image_empty]
      exact iff_of_true F.empty_mem limit_empty⟩
  obtain ⟨C,hC,g,_⟩ := limit_extension A F ∅ F.empty_mem ∅ limit_empty f
  exact ⟨C,hC,⟨g⟩⟩

end OMA.FraisseFamily

namespace OMA.FraisseFamily

open OMA.S_mo_513538 Set

private noncomputable def principal (U : Set (Finset ℕ)) (empty : ∅ ∈ U)
    (inter : ∀ S ∈ U, ∀ T ∈ U, S ∩ T ∈ U) (C : Finset ℕ) (hC : C ∈ U) : Family C := by
  classical
  refine ⟨C.powerset.filter (fun s => s ∈ U), ?_, ?_, ?_, ?_⟩
  · simp [empty]
  · simp [hC]
  · intro s hs
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
  · intro s t hs ht
    obtain ⟨hsC,hsU⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.inter_subset_left.trans (Finset.mem_powerset.mp hsC)),
       inter s hsU t (Finset.mem_filter.mp ht).2⟩

private theorem principal_iff (U : Set (Finset ℕ)) (empty : ∅ ∈ U)
    (inter : ∀ S ∈ U, ∀ T ∈ U, S ∩ T ∈ U) (C : Finset ℕ) (hC : C ∈ U)
    (s : Finset ℕ) (hs : s ⊆ C) : s ∈ (principal U empty inter C hC).members ↔ s ∈ U := by
  classical
  simp [principal, hs]

private noncomputable def reversed {U V : Set (Finset ℕ)} {A B : Finset ℕ}
    (f : LocalIso U V A B) : LocalIso V U B A := by
  let g := Function.invFunOn f.pointMap (A : Set ℕ)
  have maps : MapsTo g (B : Set ℕ) (A : Set ℕ) := f.bijOn.surjOn.mapsTo_invFunOn
  have leftInv : LeftInvOn g f.pointMap (A : Set ℕ) := f.bijOn.injOn.leftInvOn_invFunOn
  have rightInv : RightInvOn g f.pointMap (B : Set ℕ) := f.bijOn.surjOn.rightInvOn_invFunOn
  have bij : BijOn g (B : Set ℕ) (A : Set ℕ) := by
    refine ⟨maps, ?_, ?_⟩
    · intro x hx y hy h
      exact (rightInv hx).symm.trans ((congrArg f.pointMap h).trans (rightInv hy))
    · intro x hx
      exact ⟨f.pointMap x, f.bijOn.mapsTo hx, leftInv hx⟩
  refine ⟨g, bij, ?_⟩
  intro s hs
  have dom : s.image g ⊆ A := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact maps (hs hy)
  have roundtrip : (s.image g).image f.pointMap = s := by
    rw [Finset.image_image]
    calc
      _ = s.image id := Finset.image_congr (fun x hx => rightInv (hs hx))
      _ = s := Finset.image_id
  simpa only [roundtrip] using (f.mem_iff _ dom).symm

private structure Piece (U : Set (Finset ℕ)) where
  dom : Finset ℕ
  cod : Finset ℕ
  dom_mem : dom ∈ U
  cod_mem : cod ∈ U
  forward : LocalIso U U dom cod
  backward : LocalIso U U cod dom
  leftInv : LeftInvOn backward.pointMap forward.pointMap (dom : Set ℕ)
  rightInv : RightInvOn backward.pointMap forward.pointMap (cod : Set ℕ)

private noncomputable def pieceOfIso {U : Set (Finset ℕ)} {A B : Finset ℕ}
    (ha : A ∈ U) (hb : B ∈ U) (f : LocalIso U U A B) : Piece U :=
  ⟨A, B, ha, hb, f, reversed f, f.bijOn.injOn.leftInvOn_invFunOn,
    f.bijOn.surjOn.rightInvOn_invFunOn⟩

private def flip {U : Set (Finset ℕ)} (p : Piece U) : Piece U :=
  ⟨p.cod, p.dom, p.cod_mem, p.dom_mem, p.backward, p.forward, p.rightInv, p.leftInv⟩

private def PieceExtends {U : Set (Finset ℕ)} (p q : Piece U) : Prop :=
  p.dom ⊆ q.dom ∧ p.cod ⊆ q.cod ∧
    EqOn q.forward.pointMap p.forward.pointMap (p.dom : Set ℕ) ∧
    EqOn q.backward.pointMap p.backward.pointMap (p.cod : Set ℕ)

private theorem extends_of_forward {U : Set (Finset ℕ)} {p q : Piece U}
    (hdom : p.dom ⊆ q.dom)
    (hmap : EqOn q.forward.pointMap p.forward.pointMap (p.dom : Set ℕ)) : PieceExtends p q := by
  refine ⟨hdom, ?_, hmap, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := p.forward.bijOn.surjOn hy
    exact hmap hx ▸ q.forward.bijOn.mapsTo (hdom hx)
  · intro y hy
    let x := p.backward.pointMap y
    have hx : x ∈ p.dom := p.backward.bijOn.mapsTo hy
    have he : q.forward.pointMap x = y := (hmap hx).trans (p.rightInv hy)
    exact (congrArg q.backward.pointMap he.symm).trans (q.leftInv (hdom hx))

private theorem extends_trans {U : Set (Finset ℕ)} {p q r : Piece U}
    (h : PieceExtends p q) (k : PieceExtends q r) : PieceExtends p r :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, fun _ hx => (k.2.2.1 (h.1 hx)).trans (h.2.2.1 hx),
    fun _ hy => (k.2.2.2 (h.2.1 hy)).trans (h.2.2.2 hy)⟩

private def CanExtend (U : Set (Finset ℕ)) : Prop :=
  ∀ (A : Finset ℕ) (F : Family A) (S : Finset ℕ), S ∈ F.members →
    ∀ B ∈ U, ∀ f : LocalIso (F.members : Set (Finset ℕ)) U S B,
    ∃ C ∈ U, ∃ g : LocalIso (F.members : Set (Finset ℕ)) U A C,
      Set.EqOn g.pointMap f.pointMap (S : Set ℕ)

private theorem extend_dom (U : Set (Finset ℕ)) (empty : ∅ ∈ U)
    (inter : ∀ S ∈ U, ∀ T ∈ U, S ∩ T ∈ U) (caps : ∀ D : Finset ℕ, ∃ C ∈ U, D ⊆ C)
    (extend : CanExtend U) (p : Piece U) (n : ℕ) :
    ∃ q : Piece U, PieceExtends p q ∧ n ∈ q.dom := by
  obtain ⟨D, hD, hcover⟩ := caps (insert n p.dom)
  have hdom : p.dom ⊆ D := (Finset.subset_insert n _).trans hcover
  have hn : n ∈ D := hcover (Finset.mem_insert_self _ _)
  let F := principal U empty inter D hD
  have memF (s : Finset ℕ) (hs : s ⊆ D) : s ∈ F.members ↔ s ∈ U :=
    principal_iff U empty inter D hD s hs
  let small : LocalIso (F.members : Set (Finset ℕ)) U p.dom p.cod :=
    ⟨p.forward.pointMap, p.forward.bijOn,
      fun s hs => (memF s (hs.trans hdom)).trans (p.forward.mem_iff s hs)⟩
  obtain ⟨C, hC, g, hmatch⟩ :=
    extend D F p.dom ((memF _ hdom).mpr p.dom_mem) p.cod p.cod_mem small
  let full : LocalIso U U D C :=
    ⟨g.pointMap, g.bijOn, fun s hs => (memF s hs).symm.trans (g.mem_iff s hs)⟩
  exact ⟨pieceOfIso hD hC full, extends_of_forward hdom hmatch, hn⟩

private theorem extend_both (U : Set (Finset ℕ)) (empty : ∅ ∈ U)
    (inter : ∀ S ∈ U, ∀ T ∈ U, S ∩ T ∈ U) (caps : ∀ D : Finset ℕ, ∃ C ∈ U, D ⊆ C)
    (extend : CanExtend U) (p : Piece U) (n : ℕ) :
    ∃ q : Piece U, PieceExtends p q ∧ n ∈ q.dom ∧ n ∈ q.cod := by
  obtain ⟨q, hpq, hx⟩ := extend_dom U empty inter caps extend p n
  obtain ⟨r, hqr, hy⟩ := extend_dom U empty inter caps extend (flip q) n
  have back : PieceExtends q (flip r) := ⟨hqr.2.1, hqr.1, hqr.2.2.2, hqr.2.2.1⟩
  exact ⟨flip r, extends_trans hpq back, back.1 hx, hy⟩

/-- Cofinal finite caps allow the extension property on principal families
to extend every local isomorphism to a permutation of all natural numbers. -/
theorem homogeneous_of_extension (U : Set (Finset ℕ)) (empty : ∅ ∈ U)
    (inter : ∀ S ∈ U, ∀ T ∈ U, S ∩ T ∈ U) (caps : ∀ D : Finset ℕ, ∃ C ∈ U, D ⊆ C)
    (extend : ∀ (A : Finset ℕ) (F : Family A) (S : Finset ℕ), S ∈ F.members →
      ∀ B ∈ U, ∀ f : LocalIso (F.members : Set (Finset ℕ)) U S B,
      ∃ C ∈ U, ∃ g : LocalIso (F.members : Set (Finset ℕ)) U A C,
        Set.EqOn g.pointMap f.pointMap (S : Set ℕ)) :
    ∀ A ∈ U, ∀ B ∈ U, ∀ f : LocalIso U U A B,
      ∃ σ : Equiv.Perm ℕ, Set.EqOn σ f.pointMap (A : Set ℕ) ∧
        ∀ S : Finset ℕ, S ∈ U ↔ S.image σ ∈ U := by
  intro A hA B hB f
  classical
  let start := pieceOfIso hA hB f
  let grow := extend_both U empty inter caps extend
  let chain : ℕ → Piece U := Nat.rec start (fun n p => (grow p n).choose)
  have stepInfo (n : ℕ) :
      PieceExtends (chain n) (chain (n+1)) ∧ n ∈ (chain (n+1)).dom ∧ n ∈ (chain (n+1)).cod :=
    (grow (chain n) n).choose_spec
  have mono {i j : ℕ} (h : i ≤ j) : PieceExtends (chain i) (chain j) := by
    induction h with
    | refl => exact ⟨fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩
    | step h ih => exact extends_trans ih (stepInfo _).1
  let forward (x : ℕ) := (chain (x+1)).forward.pointMap x
  let backward (y : ℕ) := (chain (y+1)).backward.pointMap y
  have agrees (n x : ℕ) (hx : x ∈ (chain n).dom) : forward x = (chain n).forward.pointMap x := by
    rcases le_total n (x+1) with h | h
    · exact (mono h).2.2.1 hx
    · exact ((mono h).2.2.1 (stepInfo x).2.1).symm
  have agreesBack (n y : ℕ) (hy : y ∈ (chain n).cod) : backward y = (chain n).backward.pointMap y := by
    rcases le_total n (y+1) with h | h
    · exact (mono h).2.2.2 hy
    · exact ((mono h).2.2.2 (stepInfo y).2.2).symm
  let perm : Equiv.Perm ℕ :=
    ⟨forward, backward, fun x =>
      (agreesBack (x+1) _ ((chain (x+1)).forward.bijOn.mapsTo (stepInfo x).2.1)).trans
        ((chain (x+1)).leftInv (stepInfo x).2.1),
     fun y =>
      (agrees (y+1) _ ((chain (y+1)).backward.bijOn.mapsTo (stepInfo y).2.2)).trans
        ((chain (y+1)).rightInv (stepInfo y).2.2)⟩
  refine ⟨perm, fun x hx => agrees 0 x hx, ?_⟩
  intro s
  let n := s.sup (fun x : ℕ => x+1)
  have cover : s ⊆ (chain n).dom :=
    fun x hx => (mono (Finset.le_sup (f := fun a : ℕ => a+1) hx)).1 (stepInfo x).2.1
  have himage : s.image perm = s.image (chain n).forward.pointMap :=
    Finset.image_congr (fun x hx => agrees n x (cover hx))
  rw [himage]
  exact (chain n).forward.mem_iff _ cover

end OMA.FraisseFamily

open OMA.FraisseFamily in
theorem OMA.solution : type_of% @OMA.S_mo_513538.main := by
  exact ⟨limitFamily,Set.to_countable _,limit_empty,limit_inter,limit_universal,limit_extension,
    homogeneous_of_extension limitFamily limit_empty limit_inter limit_caps limit_extension⟩
