import OMAStatements.S_mo_112469
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# A characterization of the class-transposition group of the integers

This proves Stefan Kohl's question, Problem 17.59 of the Kourovka Notebook.
A sign-preserving affine branch on `r + mℤ` takes the form `r + km ↦ b + ka`
with `0 ≤ b < a`. Taking a common multiple of the image moduli yields a matching
between finite partitions obtained by successive splits of residue classes.

Class transpositions can move the site of a split and can permute the leaves of
a partition. Once a partition has two leaves, the order of two split arities
can be exchanged by splitting distinct leaves. Rectangular refinements in the
two possible orders, followed by global binary refinement, balance the two
arity histories while preserving the prescribed map at every integer index.

Source: https://mathoverflow.net/questions/112469
-/

-- Credit: @Dcz000

/-! The necessary direction of Kohl’s characterization and normalized affine branches. -/

namespace OMA.RCWAForward

open OMA.S_mo_112469

private theorem sign_index {r m : ℤ} (hr : 0 ≤ r) (hrm : r < m) (k : ℤ) :
    0 ≤ r+k*m ↔ 0 ≤ k := by
  constructor
  · intro h
    by_contra! hk
    have hl := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (show 0 ≤ m by omega)
    simp at hl
    omega
  · intro hk
    exact add_nonneg hr (mul_nonneg hk (by omega))

private theorem shift_class (r m x k : ℤ) :
    x+k*m ∈ residueClass r m ↔ x ∈ residueClass r m := by
  constructor
  · rintro ⟨j,hj⟩
    change r+j*m = x+k*m at hj
    refine ⟨j-k,?_⟩
    calc r+(j-k)*m = (r+j*m)-k*m := by ring
      _ = x := by rw [hj]; ring
  · rintro ⟨j,rfl⟩
    exact ⟨j+k,by ring⟩

private theorem generator_properties {f : Equiv.Perm ℤ} (hf : IsClassTransposition f) :
    (IsResidueClassWiseAffine f ∧ ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) ∧ f⁻¹ = f := by
  obtain ⟨r,s,m,n,hr,hrm,hs,hsn,_,hswap,hfix⟩ := hf
  have hsign : ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x := by
    intro x
    by_cases h1 : x ∈ residueClass r m
    · obtain ⟨k,rfl⟩ := h1
      rw [(hswap k).1]
      exact (sign_index hs hsn k).trans (sign_index hr hrm k).symm
    by_cases h2 : x ∈ residueClass s n
    · obtain ⟨k,rfl⟩ := h2
      rw [(hswap k).2]
      exact (sign_index hr hrm k).trans (sign_index hs hsn k).symm
    · rw [hfix x h1 h2]
  have hinv : f⁻¹ = f := by
    ext x
    apply f.injective
    change f (f.symm x) = f (f x)
    rw [f.apply_symm_apply]
    by_cases h1 : x ∈ residueClass r m
    · obtain ⟨k,rfl⟩ := h1
      rw [(hswap k).1,(hswap k).2]
    by_cases h2 : x ∈ residueClass s n
    · obtain ⟨k,rfl⟩ := h2
      rw [(hswap k).2,(hswap k).1]
    · rw [hfix x h1 h2,hfix x h1 h2]
  refine ⟨⟨⟨m*n,mul_pos (by omega) (by omega),?_⟩,hsign⟩,hinv⟩
  intro x _ _
  by_cases h1 : x ∈ residueClass r m
  · obtain ⟨j,rfl⟩ := h1
    refine ⟨n*n,s+j*n,fun k => ?_⟩
    rw [show r+j*m+k*(m*n) = r+(j+k*n)*m by ring,(hswap _).1]
    ring
  by_cases h2 : x ∈ residueClass s n
  · obtain ⟨j,rfl⟩ := h2
    refine ⟨m*m,r+j*m,fun k => ?_⟩
    rw [show s+j*n+k*(m*n) = s+(j+k*m)*n by ring,(hswap _).2]
    ring
  · refine ⟨m*n,x,fun k => ?_⟩
    rw [hfix]
    · ring
    · rw [show x+k*(m*n) = x+(k*n)*m by ring,shift_class]; exact h1
    · rw [show x+k*(m*n) = x+(k*m)*n by ring,shift_class]; exact h2

private theorem extend_branch {f : Equiv.Perm ℤ} {m : ℤ} (hm : 0 < m)
    (hf : ∀ r : ℤ, 0 ≤ r → r < m → ∃ a b : ℤ, ∀ k : ℤ, f (r+k*m) = a*k+b) (x : ℤ) :
    ∃ a : ℤ, ∀ k : ℤ, f (x+k*m) = f x+k*a := by
  let r := x%m
  let j := x/m
  have he : r+j*m = x := Int.emod_add_ediv_mul x m
  obtain ⟨a,b,ht⟩ := hf r (Int.emod_nonneg _ (ne_of_gt hm)) (Int.emod_lt_of_pos _ hm)
  have hb : f x = a*j+b := by simpa only [he] using ht j
  refine ⟨a,fun k => ?_⟩
  calc f (x+k*m) = f (r+(j+k)*m) := congrArg f (by rw [←he];ring)
    _ = a*(j+k)+b := ht _
    _ = f x+k*a := by rw [hb];ring

private theorem affine_mul {f g : Equiv.Perm ℤ} (hf : IsResidueClassWiseAffine f)
    (hg : IsResidueClassWiseAffine g) : IsResidueClassWiseAffine (f*g) := by
  obtain ⟨m,hm,Hf⟩ := hf
  obtain ⟨n,hn,Hg⟩ := hg
  refine ⟨n*m,mul_pos hn hm,fun r _ _ => ?_⟩
  obtain ⟨a,ha⟩ := extend_branch hn Hg r
  obtain ⟨c,hc⟩ := extend_branch hm Hf (g r)
  refine ⟨a*c,f (g r),fun k => ?_⟩
  change f (g (r+k*(n*m))) = _
  rw [show r+k*(n*m) = r+(k*m)*n by ring,ha (k*m),
    show g r+k*m*a = g r+(k*a)*m by ring,hc (k*a)]
  ring

theorem forward {f : Equiv.Perm ℤ} (hf : f ∈ classTranspositionGroup) :
    IsResidueClassWiseAffine f ∧ ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x := by
  let good := fun (g : Equiv.Perm ℤ) => IsResidueClassWiseAffine g ∧ ∀ x : ℤ, 0 ≤ g x ↔ 0 ≤ x
  have good1 : good 1 := by
    refine ⟨⟨1,by decide,fun r _ _ => ⟨1,r,fun k => by simp;ring⟩⟩,fun _ => Iff.rfl⟩
  have mul_good {g h : Equiv.Perm ℤ} (hg : good g) (hh : good h) : good (g*h) :=
    ⟨affine_mul hg.1 hh.1, fun x => (hg.2 (h x)).trans (hh.2 x)⟩
  have both : good f ∧ good f⁻¹ := by
    change f ∈ Subgroup.closure {g : Equiv.Perm ℤ | IsClassTransposition g} at hf
    induction hf using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨hgood,hinv⟩ := generator_properties hg
      exact ⟨hgood,hinv ▸ hgood⟩
    | one => exact ⟨good1,by simpa using good1⟩
    | mul g h _ _ ihg ihh =>
      exact ⟨mul_good ihg.1 ihh.1, by rw [mul_inv_rev];exact mul_good ihh.2 ihg.2⟩
    | inv g _ ih => exact ⟨ih.2,by simpa using ih.1⟩
  exact both.1

/-- A sign-preserving affine branch is an order-preserving bijection onto its image class. -/
theorem canonical_branches {f : Equiv.Perm ℤ} (hf : IsResidueClassWiseAffine f)
    (hsign : ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) :
    ∃ m : ℤ, 0 < m ∧ ∀ r : ℤ, 0 ≤ r → r < m → ∃ a b : ℤ, 0 ≤ b ∧ b < a ∧
      ∀ k : ℤ, f (r+k*m) = a*k+b := by
  obtain ⟨m,hm,h⟩ := hf
  refine ⟨m,hm,fun r hr hrm => ?_⟩
  obtain ⟨a,b,ha⟩ := h r hr hrm
  have hz := (hsign r).2 hr
  have he0 := ha 0
  simp only [mul_zero,zero_mul,add_zero,zero_add] at he0
  have hn : ¬0 ≤ f (r-m) := fun h => (by omega : ¬0 ≤ r-m) ((hsign _).1 h)
  have he1 := ha (-1)
  simp only [neg_one_mul,mul_neg_one,←sub_eq_add_neg] at he1
  exact ⟨a,b,by omega,by omega,ha⟩

end OMA.RCWAForward

/-! Canonical integer residue classes, bijections of finite partitions, and class swaps. -/

namespace OMA.RCWAConcrete

open OMA.S_mo_112469

structure Tile where
  r : ℤ
  m : ℤ
  nonneg : 0 ≤ r
  lt_mod : r < m
  deriving DecidableEq

namespace Tile

def atRank (u : Tile) (k : ℤ) : ℤ := u.r + k * u.m

def carrier (u : Tile) : Set ℤ := residueClass u.r u.m

theorem mod_pos (u : Tile) : 0 < u.m := lt_of_le_of_lt u.nonneg u.lt_mod

theorem atRank_mem (u : Tile) (k : ℤ) : u.atRank k ∈ u.carrier := ⟨k,rfl⟩

theorem atRank_injective (u : Tile) : Function.Injective u.atRank := by
  intro k j h
  change u.r + k * u.m = u.r + j * u.m at h
  exact mul_right_cancel₀ u.mod_pos.ne' (add_left_cancel h)

/-- Euclidean division recovers the signed rank, also on the negative half-line. -/
theorem ediv_atRank (u : Tile) (k : ℤ) : u.atRank k / u.m = k := by
  rw [atRank, Int.add_mul_ediv_right _ _ u.mod_pos.ne',
    Int.ediv_eq_zero_of_lt u.nonneg u.lt_mod, zero_add]

theorem emod_atRank (u : Tile) (k : ℤ) : u.atRank k % u.m = u.r := by
  rw [atRank, Int.add_mul_emod_self_right, Int.emod_eq_of_lt u.nonneg u.lt_mod]

theorem nonneg_atRank (u : Tile) (k : ℤ) : 0 ≤ u.atRank k ↔ 0 ≤ k := by
  constructor
  · intro h
    rw [← u.ediv_atRank k]
    exact Int.ediv_nonneg h u.mod_pos.le
  · intro hk
    exact add_nonneg u.nonneg (mul_nonneg hk u.mod_pos.le)

end Tile

structure Part where
  leaves : Finset Tile
  disjoint : ∀ u ∈ leaves, ∀ v ∈ leaves, u ≠ v → Disjoint u.carrier v.carrier
  cover : ∀ x : ℤ, ∃ u ∈ leaves, x ∈ u.carrier

namespace Part

abbrev Leaf (P : Part) := ↥P.leaves

theorem leaf_eq_of_mem (P : Part) {u v : P.Leaf} {x : ℤ}
    (hu : x ∈ u.val.carrier) (hv : x ∈ v.val.carrier) : u = v := by
  apply Subtype.ext
  by_contra h
  exact Set.disjoint_left.mp (P.disjoint _ u.property _ v.property h) hu hv

/-- Integer points are identified with leaf/rank pairs, with no ordering on the leaves. -/
noncomputable def coordinates (P : Part) : P.Leaf × ℤ ≃ ℤ :=
  Equiv.ofBijective (fun t : P.Leaf × ℤ => t.1.val.atRank t.2) (by
    constructor
    · rintro ⟨u,k⟩ ⟨v,j⟩ h
      change u.val.atRank k = v.val.atRank j at h
      have hleaf : u = v := P.leaf_eq_of_mem (u.val.atRank_mem k) (h ▸ v.val.atRank_mem j)
      subst v
      exact congrArg (fun i : ℤ => (u,i)) (u.val.atRank_injective h)
    · intro x
      obtain ⟨u,hu,k,hk⟩ := P.cover x
      exact ⟨(⟨u,hu⟩,k),hk⟩)

theorem coordinates_apply (P : Part) (u : P.Leaf) (k : ℤ) :
    P.coordinates (u,k) = u.val.atRank k := rfl

theorem coordinates_symm_atRank (P : Part) (u : P.Leaf) (k : ℤ) :
    P.coordinates.symm (u.val.atRank k) = (u,k) := P.coordinates.symm_apply_apply (u,k)

end Part

def Tracks (f : Equiv.Perm ℤ) (u v : Tile) : Prop := ∀ k : ℤ, f (u.atRank k) = v.atRank k

def Matches (f : Equiv.Perm ℤ) (P Q : Part) : Prop :=
  (∀ u ∈ P.leaves, ∃ v ∈ Q.leaves, Tracks f u v) ∧
    (∀ v ∈ Q.leaves, ∃ u ∈ P.leaves, Tracks f u v)

def CTEquiv (P Q : Part) : Prop := ∃ g ∈ classTranspositionGroup, Matches g P Q

theorem Tracks.symm {f : Equiv.Perm ℤ} {u v : Tile} (h : Tracks f u v) : Tracks f⁻¹ v u := by
  intro k
  change f.symm (v.atRank k) = u.atRank k
  rw [← h k, f.symm_apply_apply]

theorem Tracks.trans {f g : Equiv.Perm ℤ} {u v w : Tile} (h₁ : Tracks f u v)
    (h₂ : Tracks g v w) : Tracks (g*f) u w := fun k => (congrArg g (h₁ k)).trans (h₂ k)

theorem Matches.refl (P : Part) : Matches 1 P P :=
  ⟨fun u hu => ⟨u,hu,fun _ => rfl⟩, fun u hu => ⟨u,hu,fun _ => rfl⟩⟩

theorem Matches.symm {f : Equiv.Perm ℤ} {P Q : Part} (h : Matches f P Q) : Matches f⁻¹ Q P := by
  constructor
  · intro v hv
    obtain ⟨u,hu,ht⟩ := h.2 v hv
    exact ⟨u,hu,ht.symm⟩
  · intro u hu
    obtain ⟨v,hv,ht⟩ := h.1 u hu
    exact ⟨v,hv,ht.symm⟩

theorem Matches.trans {f g : Equiv.Perm ℤ} {P Q R : Part} (hf : Matches f P Q)
    (hg : Matches g Q R) : Matches (g*f) P R := by
  constructor
  · intro u hu
    obtain ⟨v,hv,ht⟩ := hf.1 u hu
    obtain ⟨w,hw,ht'⟩ := hg.1 v hv
    exact ⟨w,hw,ht.trans ht'⟩
  · intro w hw
    obtain ⟨v,hv,ht'⟩ := hg.2 w hw
    obtain ⟨u,hu,ht⟩ := hf.2 v hv
    exact ⟨u,hu,ht.trans ht'⟩

theorem CTEquiv.refl (P : Part) : CTEquiv P P := ⟨1,classTranspositionGroup.one_mem,Matches.refl P⟩

theorem CTEquiv.symm {P Q : Part} (h : CTEquiv P Q) : CTEquiv Q P := by
  obtain ⟨g,hg,hm⟩ := h
  exact ⟨g⁻¹,classTranspositionGroup.inv_mem hg,hm.symm⟩

theorem CTEquiv.trans {P Q R : Part} (h₁ : CTEquiv P Q) (h₂ : CTEquiv Q R) : CTEquiv P R := by
  obtain ⟨f,hf,hm⟩ := h₁
  obtain ⟨g,hg,hn⟩ := h₂
  exact ⟨g*f,classTranspositionGroup.mul_mem hg hf,hm.trans hn⟩

/-- The unique permutation of the integers that realizes a prescribed matching of leaf labels
and preserves the integer rank of every point. -/
noncomputable def realize {P Q : Part} (e : P.Leaf ≃ Q.Leaf) : Equiv.Perm ℤ :=
  P.coordinates.symm.trans ((e.prodCongr (Equiv.refl ℤ)).trans Q.coordinates)

theorem realize_tracks {P Q : Part} (e : P.Leaf ≃ Q.Leaf) (u : P.Leaf) :
    Tracks (realize e) u.val (e u).val := by
  intro k
  change Q.coordinates ((e.prodCongr (Equiv.refl ℤ)) (P.coordinates.symm (u.val.atRank k))) = _
  rw [P.coordinates_symm_atRank]
  rfl

theorem matches_of_leaf_equiv {P Q : Part} (e : P.Leaf ≃ Q.Leaf) : Matches (realize e) P Q := by
  constructor
  · intro u hu
    let v := e ⟨u,hu⟩
    exact ⟨v.val,v.property,realize_tracks e ⟨u,hu⟩⟩
  · intro v hv
    let u := e.symm ⟨v,hv⟩
    refine ⟨u.val,u.property,?_⟩
    simpa only [u,e.apply_symm_apply] using realize_tracks e u

theorem eq_realize_of_tracks {P Q : Part} {f : Equiv.Perm ℤ} (e : P.Leaf ≃ Q.Leaf)
    (h : ∀ u : P.Leaf, Tracks f u.val (e u).val) : f = realize e := by
  ext x
  obtain ⟨⟨u,k⟩,rfl⟩ := P.coordinates.surjective x
  exact (h u k).trans (realize_tracks e u k).symm

theorem realize_refl (P : Part) : realize (Equiv.refl P.Leaf) = 1 :=
  (eq_realize_of_tracks (Equiv.refl P.Leaf) (fun _ _ => rfl)).symm

theorem realize_trans {P Q R : Part} (e : P.Leaf ≃ Q.Leaf) (d : Q.Leaf ≃ R.Leaf) :
    realize (e.trans d) = realize d * realize e :=
  (eq_realize_of_tracks (e.trans d) (fun u => (realize_tracks e u).trans (realize_tracks d (e u)))).symm

theorem realize_swap_isCT (P : Part) (u v : P.Leaf) (hne : u ≠ v) :
    IsClassTransposition (realize (Equiv.swap u v)) := by
  classical
  have hval : u.val ≠ v.val := fun eq => hne (Subtype.ext eq)
  refine ⟨u.val.r,v.val.r,u.val.m,v.val.m,u.val.nonneg,u.val.lt_mod,v.val.nonneg,v.val.lt_mod,
    P.disjoint _ u.property _ v.property hval,?_,?_⟩
  · intro k
    exact ⟨by simpa only [Equiv.swap_apply_left, Tile.atRank] using realize_tracks (Equiv.swap u v) u k,
      by simpa only [Equiv.swap_apply_right, Tile.atRank] using realize_tracks (Equiv.swap u v) v k⟩
  · intro x hxu hxv
    obtain ⟨⟨w,k⟩,rfl⟩ := P.coordinates.surjective x
    have hwu : w ≠ u := fun eq => hxu (eq ▸ w.val.atRank_mem k)
    have hwv : w ≠ v := fun eq => hxv (eq ▸ w.val.atRank_mem k)
    simpa only [Equiv.swap_apply_of_ne_of_ne hwu hwv, Part.coordinates_apply] using
      realize_tracks (Equiv.swap u v) w k

theorem realize_leaf_perm_mem (P : Part) (σ : Equiv.Perm P.Leaf) :
    realize σ ∈ classTranspositionGroup := by
  classical
  refine σ.swap_induction_on ?_ ?_
  · change realize (Equiv.refl P.Leaf) ∈ _
    rw [realize_refl]
    exact classTranspositionGroup.one_mem
  · intro e u v huv he
    change realize (e.trans (Equiv.swap u v)) ∈ _
    rw [realize_trans]
    exact classTranspositionGroup.mul_mem (Subgroup.subset_closure (realize_swap_isCT P u v huv)) he

theorem Matches.exists_leaf_equiv {P Q : Part} {f : Equiv.Perm ℤ} (h : Matches f P Q) :
    ∃ e : P.Leaf ≃ Q.Leaf, ∀ u : P.Leaf, Tracks f u.val (e u).val := by
  classical
  have pick (u : P.Leaf) : ∃ v : Q.Leaf, Tracks f u.val v.val := by
    obtain ⟨v,hv,ht⟩ := h.1 u.val u.property
    exact ⟨⟨v,hv⟩,ht⟩
  choose e he using pick
  have inj : Function.Injective e := by
    intro u v eq
    have hu := he u 0
    rw [eq] at hu
    have same := f.injective (hu.trans (he v 0).symm)
    exact P.leaf_eq_of_mem (u.val.atRank_mem 0) (same ▸ v.val.atRank_mem 0)
  have surj : Function.Surjective e := by
    intro v
    obtain ⟨u,hu,ht⟩ := h.2 v.val v.property
    let a : P.Leaf := ⟨u,hu⟩
    refine ⟨a,Q.leaf_eq_of_mem ((e a).val.atRank_mem 0) ?_⟩
    have same : (e a).val.atRank 0 = v.val.atRank 0 := (he a 0).symm.trans (ht 0)
    exact same ▸ v.val.atRank_mem 0
  exact ⟨Equiv.ofBijective e ⟨inj,surj⟩,he⟩

theorem mem_of_matches_of_ctEquiv {f : Equiv.Perm ℤ} {P Q : Part}
    (hf : Matches f P Q) (h : CTEquiv P Q) : f ∈ classTranspositionGroup := by
  obtain ⟨g,hg,hm⟩ := h
  have self := hf.trans hm.symm
  obtain ⟨e,he⟩ := self.exists_leaf_equiv
  have correction : g⁻¹ * f ∈ classTranspositionGroup := (eq_realize_of_tracks e he).symm ▸ realize_leaf_perm_mem P e
  simpa only [←mul_assoc,mul_inv_cancel,one_mul] using classTranspositionGroup.mul_mem hg correction

namespace Tile

def root : Tile := ⟨0,1,by decide,by decide⟩

theorem root_atRank (k : ℤ) : root.atRank k = k := by simp [atRank,root]

/-- Child offsets use increasing Euclidean remainders. All subsequent ranks are signed. -/
def child (u : Tile) {p : ℕ} (j : Fin p) : Tile where
  r := u.r + (j.val : ℤ) * u.m
  m := (p : ℤ) * u.m
  nonneg := add_nonneg u.nonneg (mul_nonneg (Int.natCast_nonneg _) u.mod_pos.le)
  lt_mod := by
    have hj : (j.val : ℤ) + 1 ≤ (p : ℤ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    calc
      _ < ((j.val : ℤ)+1)*u.m := by nlinarith [u.lt_mod]
      _ ≤ _ := mul_le_mul_of_nonneg_right hj u.mod_pos.le

theorem child_atRank (u : Tile) {p : ℕ} (j : Fin p) (k : ℤ) :
    (u.child j).atRank k = u.atRank ((j.val : ℤ) + k * (p : ℤ)) := by
  dsimp [atRank,child]
  ring

theorem child_subset (u : Tile) {p : ℕ} (j : Fin p) : (u.child j).carrier ⊆ u.carrier := by
  rintro x ⟨k,hk⟩
  exact ⟨_,(u.child_atRank j k).symm.trans hk⟩

theorem child_disjoint (u : Tile) {p : ℕ} (i j : Fin p) (hne : i ≠ j) :
    Disjoint (u.child i).carrier (u.child j).carrier := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨k,hk⟩ ⟨l,hl⟩
  have he := (u.child_atRank i k).symm.trans (hk.trans (hl.symm.trans (u.child_atRank j l)))
  have eq := congrArg (fun t : ℤ => t % (p : ℤ)) (u.atRank_injective he)
  have hi : (i.val : ℤ) < p := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < p := by exact_mod_cast j.isLt
  simp only [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) hi,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hj] at eq
  exact hne (Fin.ext (by exact_mod_cast eq))

theorem exists_child_of_mem (u : Tile) (p : ℕ) (hp : 0 < p) {x : ℤ} (hx : x ∈ u.carrier) :
    ∃ j : Fin p, x ∈ (u.child j).carrier := by
  obtain ⟨k,hk⟩ := hx
  have : NeZero p := ⟨hp.ne'⟩
  let pair := Int.divModEquiv p k
  have he : pair.1 * (p : ℤ) + (pair.2.val : ℤ) = k := (Int.divModEquiv p).symm_apply_apply k
  refine ⟨pair.2,pair.1,(u.child_atRank pair.2 pair.1).trans ?_⟩
  rw [add_comm,he]
  exact hk

end Tile

namespace Part

theorem ext {P Q : Part} (h : P.leaves = Q.leaves) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

def root : Part where
  leaves := {Tile.root}
  disjoint := by
    intro a ha b hb h
    simp only [Finset.mem_singleton] at ha hb
    exact False.elim (h (ha.trans hb.symm))
  cover := fun x => ⟨Tile.root,Finset.mem_singleton_self _,x,Tile.root_atRank x⟩

def rootLeaf : root.Leaf := ⟨Tile.root,Finset.mem_singleton_self _⟩

def splitLeaves (P : Part) (u : P.Leaf) (p : ℕ) : Finset Tile :=
  (P.leaves.erase u.val) ∪ Finset.univ.image (fun j : Fin p => u.val.child j)

theorem mem_splitLeaves (P : Part) (u : P.Leaf) (p : ℕ) (v : Tile) :
    v ∈ P.splitLeaves u p ↔
      (v ∈ P.leaves ∧ v ≠ u.val) ∨ ∃ j : Fin p, v = u.val.child j := by
  simp only [splitLeaves, Finset.mem_union, Finset.mem_erase, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨h,hv⟩ | ⟨j,hj⟩)
    · exact Or.inl ⟨hv,h⟩
    · exact Or.inr ⟨j,hj.symm⟩
  · rintro (⟨hv,h⟩ | ⟨j,hj⟩)
    · exact Or.inl ⟨h,hv⟩
    · exact Or.inr ⟨j,hj.symm⟩

def split (P : Part) (u : P.Leaf) (p : ℕ) (hp : 0 < p) : Part where
  leaves := P.splitLeaves u p
  disjoint := by
    intro a ha b hb hne
    rcases (P.mem_splitLeaves u p a).1 ha with ha | ⟨i,rfl⟩ <;>
      rcases (P.mem_splitLeaves u p b).1 hb with hb | ⟨j,rfl⟩
    · exact P.disjoint a ha.1 b hb.1 hne
    · exact (P.disjoint a ha.1 u.val u.property ha.2).mono_right (u.val.child_subset j)
    · exact (P.disjoint u.val u.property b hb.1 hb.2.symm).mono_left (u.val.child_subset i)
    · exact u.val.child_disjoint i j (fun h => hne (h ▸ rfl))
  cover := by
    intro x
    obtain ⟨v,hv,hx⟩ := P.cover x
    by_cases h : v = u.val
    · subst v
      obtain ⟨j,hj⟩ := u.val.exists_child_of_mem p hp hx
      exact ⟨u.val.child j,(P.mem_splitLeaves u p _).2 (Or.inr ⟨j,rfl⟩),hj⟩
    · exact ⟨v,(P.mem_splitLeaves u p _).2 (Or.inl ⟨hv,h⟩),hx⟩

theorem mem_split (P : Part) (u : P.Leaf) (p : ℕ) (hp : 0 < p) (v : Tile) :
    v ∈ (P.split u p hp).leaves ↔
      (v ∈ P.leaves ∧ v ≠ u.val) ∨ ∃ j : Fin p, v = u.val.child j :=
  P.mem_splitLeaves u p v

def uniform (p : ℕ) (hp : 0 < p) : Part := root.split rootLeaf p hp

theorem mem_uniform (p : ℕ) (hp : 0 < p) (v : Tile) :
    v ∈ (uniform p hp).leaves ↔ ∃ j : Fin p, v = Tile.root.child j := by
  rw [uniform,mem_split]
  change (v ∈ ({Tile.root} : Finset Tile) ∧ v ≠ Tile.root) ∨ _ ↔ _
  simp [rootLeaf]

end Part

theorem Tile.ext {u v : Tile} (hr : u.r = v.r) (hm : u.m = v.m) : u = v := by
  cases u
  cases v
  cases hr
  cases hm
  rfl

theorem Tile.child_injective (u : Tile) (p : ℕ) :
    Function.Injective (fun j : Fin p => u.child j) := by
  intro i j eq
  have vr : u.r + (i.val : ℤ)*u.m = u.r + (j.val : ℤ)*u.m := congrArg Tile.r eq
  have vi := mul_right_cancel₀ u.mod_pos.ne' (add_left_cancel vr)
  exact Fin.ext (by exact_mod_cast vi)

theorem Part.child_ne_other (P : Part) {u v : P.Leaf} (hne : u ≠ v) {p : ℕ} (j : Fin p) :
    u.val.child j ≠ v.val := by
  intro eq
  apply hne
  have inside := (u.val.child j).atRank_mem 0
  apply P.leaf_eq_of_mem (u.val.child_subset j inside)
  rw [← eq]
  exact inside

theorem Tile.child_one (u : Tile) (j : Fin 1) : u.child j = u := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  apply Tile.ext <;> simp [Tile.child]

theorem Part.split_one (P : Part) (u : P.Leaf) (hp : 0 < (1 : ℕ)) : P.split u 1 hp = P := by
  apply Part.ext
  ext v
  rw [Part.mem_split]
  constructor
  · rintro (⟨hv,_⟩ | ⟨j,hj⟩)
    · exact hv
    · rw [hj,Tile.child_one]
      exact u.property
  · intro hv
    by_cases h : v = u.val
    · exact Or.inr ⟨0,h.trans (u.val.child_one 0).symm⟩
    · exact Or.inl ⟨hv,h⟩

theorem Part.uniform_one (hp : 0 < (1 : ℕ)) : uniform 1 hp = root := root.split_one rootLeaf hp

end OMA.RCWAConcrete

/-! Split histories for finite partitions into residue classes. The abstract result uses
site transport, commutation of two splits on distinct sites, and the two orders of a
rectangular refinement. -/

namespace OMA.RCWAHistory

universe u

abbrev Arity := {n : ℕ // 2 ≤ n}

def binary : Arity := ⟨2, by decide⟩

inductive Hist {X : Type u} (step : Arity → X → X → Prop) : X → List Arity → X → Prop
  | nil (a : X) : Hist step a [] a
  | cons {a b c : X} {p : Arity} {ps : List Arity} :
      step p a b → Hist step b ps c → Hist step a (p :: ps) c

namespace Hist

variable {X : Type u} {step : Arity → X → X → Prop}

theorem append {a b c : X} {ps qs : List Arity}
    (h : Hist step a ps b) (k : Hist step b qs c) : Hist step a (ps ++ qs) c := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h (ih k)

theorem one {a b : X} {p : Arity} (h : step p a b) : Hist step a [p] b :=
  .cons h (.nil b)

theorem of_cons {a c : X} {p : Arity} {ps : List Arity} (h : Hist step a (p :: ps) c) :
    ∃ b, step p a b ∧ Hist step b ps c := by cases h with | cons h k => exact ⟨_, h, k⟩

theorem of_nil {a b : X} (h : Hist step a [] b) : a = b := by cases h; rfl

end Hist

structure Laws (X : Type u) where
  rel : X → X → Prop
  eqv : Equivalence rel
  wide : X → Prop
  step : Arity → X → X → Prop
  possible : ∀ p a, ∃ b, step p a b
  stays_wide : ∀ {p a b}, wide a → step p a b → wide b
  align : ∀ {p a b a' b'}, rel a b → step p a a' → step p b b' → rel a' b'
  diamond : ∀ a, wide a → ∀ p q, ∃ u v w,
    step p a u ∧ step q u w ∧ step q a v ∧ step p v w

namespace Laws

variable {X : Type u} (L : Laws X)

theorem history_exists (a : X) (ps : List Arity) : ∃ b, Hist L.step a ps b := by
  induction ps generalizing a with
  | nil => exact ⟨a, .nil a⟩
  | cons p ps ih =>
    obtain ⟨b, hab⟩ := L.possible p a
    obtain ⟨c, hbc⟩ := ih b
    exact ⟨c, .cons hab hbc⟩

theorem same_history {a b c d : X} {ps : List Arity}
    (hab : L.rel a b) (hc : Hist L.step a ps c) (hd : Hist L.step b ps d) : L.rel c d := by
  induction hc generalizing b d with
  | nil => exact (Hist.of_nil hd) ▸ hab
  | cons h _ ih =>
    obtain ⟨q, hq, hrest⟩ := Hist.of_cons hd
    exact ih (L.align hab h hq) hrest

theorem permuted_history {ps qs : List Arity} (perm : ps.Perm qs) {a b c d : X}
    (hwide : L.wide a) (hab : L.rel a b) (hc : Hist L.step a ps c)
    (hd : Hist L.step b qs d) : L.rel c d := by
  induction perm generalizing a b c d with
  | nil => exact L.same_history hab hc hd
  | cons p _ ih =>
    obtain ⟨a', ha', ac⟩ := Hist.of_cons hc
    obtain ⟨b', hb', bd⟩ := Hist.of_cons hd
    exact ih (L.stays_wide hwide ha') (L.align hab ha' hb') ac bd
  | swap p q ps =>
    obtain ⟨a₁, aq, ac⟩ := Hist.of_cons hc
    obtain ⟨a₂, ap, ac⟩ := Hist.of_cons ac
    obtain ⟨b₁, bp, bd⟩ := Hist.of_cons hd
    obtain ⟨b₂, bq, bd⟩ := Hist.of_cons bd
    obtain ⟨u,v,w,qu,pw,pv,qw⟩ := L.diamond a hwide q p
    have left := L.align (L.align (L.eqv.refl a) aq qu) ap pw
    have right := L.align (L.align hab pv bp) qw bq
    exact L.same_history (L.eqv.trans left right) ac bd
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨middle, hm⟩ := L.history_exists a _
    exact L.eqv.trans (ih₁ hwide (L.eqv.refl a) hc hm) (ih₂ hwide hab hm hd)

end Laws

def gridOuter (p : Arity) : List Arity := p :: List.replicate p.val binary

def gridInner (p : Arity) : List Arity := [binary, p, p]

def extraLeaves (ps : List Arity) : ℕ := (ps.map (fun p => p.val - 1)).sum

def doubled (ps : List Arity) : List Arity := ps.flatMap (fun p => [p,p])

private theorem sum_arities (ps : List Arity) : (ps.map Subtype.val).sum = extraLeaves ps + ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h : extraLeaves (p :: ps) = p.val - 1 + extraLeaves ps := rfl
    rw [h,ih];have := p.property;omega

private theorem count_outer (ps : List Arity) (z : Arity) :
    (ps.flatMap gridOuter).count z = ps.count z + (if z = binary then (ps.map Subtype.val).sum else 0) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.count_append, ih, gridOuter, List.count_cons,
      List.count_replicate, List.map_cons, List.sum_cons, beq_iff_eq]
    by_cases hz : binary = z
    · simp only [if_pos hz, if_pos hz.symm]; omega
    · simp only [if_neg hz, if_neg (Ne.symm hz)]; omega

private theorem count_inner (ps : List Arity) (z : Arity) :
    (ps.flatMap gridInner).count z = 2 * ps.count z + (if z = binary then ps.length else 0) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.count_append, ih, gridInner, List.count_cons,
      List.count_nil, List.length_cons, beq_iff_eq]
    by_cases hz : binary = z
    · simp only [if_pos hz, if_pos hz.symm]; omega
    · simp only [if_neg hz, if_neg (Ne.symm hz)]; omega

/-- Pairing the two possible orders of each rectangular grid balances every arity. -/
theorem balanced (ps qs : List Arity) (h : extraLeaves ps = extraLeaves qs) :
    ((ps ++ ps.flatMap gridOuter) ++ qs.flatMap gridInner).Perm
      ((qs ++ ps.flatMap gridInner) ++ qs.flatMap gridOuter) := by
  apply List.perm_iff_count.mpr
  intro z
  simp only [List.count_append,count_outer,count_inner]
  by_cases hz : z = binary
  · simp only [hz,ite_true,sum_arities];omega
  · simp only [hz,ite_false];omega

theorem doubled_perm {ps qs : List Arity} (h : ps.Perm qs) : (doubled ps).Perm (doubled qs) :=
  h.flatMap (fun _ _ => List.Perm.refl _)

theorem double_history {X : Type u} {step : Arity → X → X → Prop} (double : X → X)
    (hs : ∀ {p a b}, step p a b → Hist step (double a) [p,p] (double b))
    {a b : X} {ps : List Arity} (h : Hist step a ps b) : Hist step (double a) (doubled ps) (double b) := by
  induction h with
  | nil => exact .nil _
  | cons head _ ih => exact (hs head).append ih

private theorem pair_grids {X : Type u} {step : Arity → X → X → Prop} (matchRel : X → X → Prop)
    (left right : Arity → List Arity)
    (grid : ∀ p a b, matchRel a b → ∃ a' b',
      Hist step a (left p) a' ∧ Hist step b (right p) b' ∧ matchRel a' b')
    (ps : List Arity) (a b : X) (h : matchRel a b) : ∃ a' b',
      Hist step a (ps.flatMap left) a' ∧ Hist step b (ps.flatMap right) b' ∧ matchRel a' b' := by
  induction ps generalizing a b with
  | nil => exact ⟨a,b,.nil _,.nil _,h⟩
  | cons p ps ih =>
    obtain ⟨aa,bb,ha,hb,hm⟩ := grid p a b h
    obtain ⟨a',b',hs,ht,h'⟩ := ih aa bb hm
    exact ⟨a',b',ha.append hs,hb.append ht,h'⟩

/-- A prescribed map between two natural partitions has refinements whose splits agree
up to placement and permutation. The `matchRel` keeps that same prescribed map throughout. -/
theorem realize_refinements {X : Type u} (L : Laws X) (base : X) (double : X → X)
    (wide_double : L.wide (double base))
    (split_double : ∀ {p a b}, L.step p a b → Hist L.step (double a) [p,p] (double b))
    (matchRel : X → X → Prop) (match_double : ∀ {a b}, matchRel a b → matchRel (double a) (double b))
    (out_in : ∀ p a b, matchRel a b → ∃ a' b',
      Hist L.step a (gridOuter p) a' ∧ Hist L.step b (gridInner p) b' ∧ matchRel a' b')
    (in_out : ∀ p a b, matchRel a b → ∃ a' b',
      Hist L.step a (gridInner p) a' ∧ Hist L.step b (gridOuter p) b' ∧ matchRel a' b')
    {ps qs : List Arity} {a b : X} (pa : Hist L.step base ps a) (qb : Hist L.step base qs b)
    (equal_growth : extraLeaves ps = extraLeaves qs) (hm : matchRel a b) :
    ∃ P Q, matchRel P Q ∧ L.rel P Q := by
  obtain ⟨a₁,b₁,sa₁,sb₁,hm₁⟩ := pair_grids matchRel gridOuter gridInner out_in ps a b hm
  obtain ⟨a₂,b₂,sa₂,sb₂,hm₂⟩ := pair_grids matchRel gridInner gridOuter in_out qs a₁ b₁ hm₁
  have ra := double_history double split_double ((pa.append sa₁).append sa₂)
  have rb := double_history double split_double ((qb.append sb₁).append sb₂)
  exact ⟨double a₂,double b₂,match_double hm₂,
    L.permuted_history (doubled_perm (balanced ps qs equal_growth)) wide_double (L.eqv.refl _) ra rb⟩

end OMA.RCWAHistory

/-! Canonical maps between residue partitions are compatible with splitting arbitrary
sites. Two operations on distinct sites commute, and an arity-p split adds p−1 leaves. -/

namespace OMA.RCWALaws

open OMA.RCWAConcrete OMA.RCWAHistory OMA.S_mo_112469

def Step (p : Arity) (P Q : Part) : Prop :=
  ∃ u : P.Leaf, Q = P.split u p.val (by have := p.property; omega)

def Wide (P : Part) : Prop := 2 ≤ P.leaves.card

theorem tracks_child {f : Equiv.Perm ℤ} {u v : Tile} (h : Tracks f u v) {p : ℕ} (j : Fin p) :
    Tracks f (u.child j) (v.child j) := by
  intro k
  rw [Tile.child_atRank,Tile.child_atRank,h]

private theorem split_outgoing {P Q : Part} {f : Equiv.Perm ℤ} (h : Matches f P Q)
    {u : P.Leaf} {v : Q.Leaf} (huv : Tracks f u.val v.val) (p : ℕ) (hp : 0 < p) :
    ∀ t ∈ (P.split u p hp).leaves, ∃ w ∈ (Q.split v p hp).leaves, Tracks f t w := by
  intro t ht
  rcases (P.mem_split u p hp t).mp ht with ⟨oldt, diff⟩ | ⟨j,rfl⟩
  · obtain ⟨w,hw,htw⟩ := h.1 t oldt
    have hwv : w ≠ v.val := by
      intro eq
      have same := f.injective ((htw 0).trans (eq ▸ (huv 0).symm))
      have same_leaf : (⟨t,oldt⟩ : P.Leaf) = u :=
        P.leaf_eq_of_mem (t.atRank_mem 0) (same ▸ u.val.atRank_mem 0)
      exact diff (congrArg Subtype.val same_leaf)
    exact ⟨w,(Q.mem_split v p hp w).mpr (Or.inl ⟨hw,hwv⟩),htw⟩
  · exact ⟨v.val.child j,(Q.mem_split v p hp _).mpr (Or.inr ⟨j,rfl⟩),tracks_child huv j⟩

/-- Splitting two corresponding classes pairs the refined children by the same digit. -/
theorem matches_split_at {P Q : Part} {f : Equiv.Perm ℤ} (h : Matches f P Q)
    {u : P.Leaf} {v : Q.Leaf} (huv : Tracks f u.val v.val) (p : ℕ) (hp : 0 < p) :
    Matches f (P.split u p hp) (Q.split v p hp) := by
  refine ⟨split_outgoing h huv p hp,?_⟩
  intro w hw
  obtain ⟨t,ht,hwt⟩ := split_outgoing h.symm huv.symm p hp w hw
  exact ⟨t,ht,by simpa using hwt.symm⟩

/-- An arbitrary chosen target site can first be reached by a transposition of target leaves. -/
theorem align {p : Arity} {P Q A B : Part} (h : CTEquiv P Q) (hA : Step p P A)
    (hB : Step p Q B) : CTEquiv A B := by
  classical
  obtain ⟨u,rfl⟩ := hA
  obtain ⟨v,rfl⟩ := hB
  obtain ⟨g,hg,hm⟩ := h
  obtain ⟨e,he⟩ := hm.exists_leaf_equiv
  let σ := Equiv.swap (e u) v
  have hit : Tracks (realize σ*g) u.val v.val := by
    have h' := (he u).trans (realize_tracks σ (e u))
    simpa [σ] using h'
  exact ⟨realize σ*g,classTranspositionGroup.mul_mem (realize_leaf_perm_mem Q σ) hg,
    matches_split_at (hm.trans (matches_of_leaf_equiv σ)) hit _ _⟩

theorem card_split (P : Part) (u : P.Leaf) (p : ℕ) (hp : 0 < p) :
    (P.split u p hp).leaves.card = P.leaves.card + (p - 1) := by
  classical
  have d : Disjoint (P.leaves.erase u.val) (Finset.univ.image (fun i : Fin p => u.val.child i)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hkids
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hkids
    obtain ⟨hne,hold⟩ := Finset.mem_erase.mp hx
    let v : P.Leaf := ⟨u.val.child i,hold⟩
    exact P.child_ne_other (u := u) (v := v) (fun eq => hne ((congrArg Subtype.val eq).symm)) i rfl
  change ((P.leaves.erase u.val) ∪ Finset.univ.image (fun i : Fin p => u.val.child i)).card = _
  rw [Finset.card_union_of_disjoint d,Finset.card_image_of_injective _ (u.val.child_injective p)]
  simp only [Finset.card_univ,Fintype.card_fin]
  have := Finset.card_erase_add_one u.property
  omega

theorem possible (p : Arity) (P : Part) : ∃ Q, Step p P Q := by
  obtain ⟨u,hu,_⟩ := P.cover 0
  exact ⟨_,⟨u,hu⟩,rfl⟩

theorem stays_wide {p : Arity} {P Q : Part} (wide : Wide P) (h : Step p P Q) : Wide Q := by
  obtain ⟨u,rfl⟩ := h
  change 2 ≤ (P.split u p.val _).leaves.card
  rw [card_split]
  exact wide.trans (Nat.le_add_right _ _)

/-- The two final partitions obtained by splitting distinct sites are literally equal. -/
theorem separate_splits (P : Part) (u v : P.Leaf) (hne : u ≠ v)
    (p q : Arity) : ∃ A B C, Step p P A ∧ Step q A C ∧ Step q P B ∧ Step p B C := by
  classical
  have hp : 0 < p.val := by have := p.property; omega
  have hq : 0 < q.val := by have := q.property; omega
  have uv : u.val ≠ v.val := fun h => hne (Subtype.ext h)
  let A := P.split u p.val hp
  let B := P.split v q.val hq
  let v' : A.Leaf := ⟨v.val,(P.mem_split u p.val hp _).mpr (Or.inl ⟨v.property,uv.symm⟩)⟩
  let u' : B.Leaf := ⟨u.val,(P.mem_split v q.val hq _).mpr (Or.inl ⟨u.property,uv⟩)⟩
  have he : A.split v' q.val hq = B.split u' p.val hp := by
    apply OMA.RCWAConcrete.Part.ext
    ext x
    rw [A.mem_split,B.mem_split]
    change ((x ∈ (P.split u p.val hp).leaves ∧ x ≠ v.val) ∨ ∃ i : Fin q.val, x = v.val.child i) ↔
      ((x ∈ (P.split v q.val hq).leaves ∧ x ≠ u.val) ∨ ∃ i : Fin p.val, x = u.val.child i)
    rw [P.mem_split,P.mem_split]
    constructor
    · rintro (⟨(⟨hold,hnu⟩ | ⟨i,hi⟩),hnv⟩ | ⟨j,rfl⟩)
      · exact Or.inl ⟨Or.inl ⟨hold,hnv⟩,hnu⟩
      · exact Or.inr ⟨i,hi⟩
      · exact Or.inl ⟨Or.inr ⟨j,rfl⟩,P.child_ne_other hne.symm j⟩
    · rintro (⟨(⟨hold,hnv⟩ | ⟨j,hj⟩),hnu⟩ | ⟨i,rfl⟩)
      · exact Or.inl ⟨Or.inl ⟨hold,hnu⟩,hnv⟩
      · exact Or.inr ⟨j,hj⟩
      · exact Or.inl ⟨Or.inr ⟨i,rfl⟩,P.child_ne_other hne i⟩
  exact ⟨A,B,A.split v' q.val hq,⟨u,rfl⟩,⟨v',rfl⟩,⟨v,rfl⟩,⟨u',he⟩⟩

theorem diamond (P : Part) (h : Wide P) (p q : Arity) :
    ∃ A B C, Step p P A ∧ Step q A C ∧ Step q P B ∧ Step p B C := by
  obtain ⟨u,v,hu,hv,hne⟩ := Finset.one_lt_card_iff.mp h
  exact separate_splits P ⟨u,hu⟩ ⟨v,hv⟩ (fun e => hne (congrArg Subtype.val e)) p q

def laws : Laws Part where
  rel := CTEquiv
  eqv := ⟨CTEquiv.refl,fun h => h.symm,fun h => h.trans⟩
  wide := Wide
  step := Step
  possible := possible
  stays_wide := stays_wide
  align := align
  diamond := diamond

theorem hist_card {P Q : Part} {ps : List Arity} (h : Hist Step P ps Q) :
    Q.leaves.card = P.leaves.card + extraLeaves ps := by
  induction h with
  | nil => simp [extraLeaves]
  | @cons P A Q p ps h _ ih =>
    obtain ⟨u,rfl⟩ := h
    rw [card_split] at ih
    have expand : extraLeaves (p :: ps) = p.val - 1 + extraLeaves ps := rfl
    rw [expand];omega

theorem equal_growth_of_matches {f : Equiv.Perm ℤ} {root P Q : Part} {ps qs : List Arity}
    (hp : Hist Step root ps P) (hq : Hist Step root qs Q) (h : Matches f P Q) :
    extraLeaves ps = extraLeaves qs := by
  obtain ⟨e,_⟩ := h.exists_leaf_equiv
  have same : P.leaves.card = Q.leaves.card := by simpa [Part.Leaf] using Fintype.card_congr e
  have a := hist_card hp
  have b := hist_card hq
  omega

end OMA.RCWALaws

/-! Finite simultaneous refinements of arithmetic residue partitions. -/

namespace OMA.RCWAGrids

open OMA.RCWAConcrete OMA.RCWAHistory

private theorem arity_pos (p : Arity) : 0 < p.val := lt_of_lt_of_le (by decide) p.property

def Step (p : Arity) (P Q : Part) : Prop :=
  ∃ u : P.Leaf, Q = P.split u p.val (arity_pos p)

private theorem eq_parent_of_child {P : Part} {u v : Tile} (hu : u ∈ P.leaves)
    (hv : v ∈ P.leaves) {p : ℕ} (j : Fin p) (eq : v = u.child j) : v = u := by
  subst v
  have hz := (u.child j).atRank_mem 0
  exact congrArg Subtype.val
    (P.leaf_eq_of_mem (u := ⟨u.child j, hv⟩) (v := ⟨u, hu⟩) hz (u.child_subset j hz))

theorem parents_eq_of_child_eq {P : Part} {u v : Tile} (hu : u ∈ P.leaves)
    (hv : v ∈ P.leaves) {p q : ℕ} (i : Fin p) (j : Fin q)
    (eq : u.child i = v.child j) : u = v := by
  have hz := (u.child i).atRank_mem 0
  have hz' : (u.child i).atRank 0 ∈ (v.child j).carrier := eq ▸ hz
  exact congrArg Subtype.val
    (P.leaf_eq_of_mem (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)
      (u.child_subset i hz) (v.child_subset j hz'))

private theorem tracks_child {f : Equiv.Perm ℤ} {u v : Tile} (h : Tracks f u v)
    {p : ℕ} (j : Fin p) : Tracks f (u.child j) (v.child j) := by
  intro k
  simpa only [Tile.child_atRank] using h ((j.val : ℤ) + k * p)

/-- Split each selected original leaf once. The stated membership formula keeps
the unaffected leaves and describes every new one with its original parent. -/
theorem refine_set (p : Arity) (S : Finset Tile) (P : Part) (hS : S ⊆ P.leaves) :
    ∃ Q, Hist Step P (List.replicate S.card p) Q ∧
      ∀ v, v ∈ Q.leaves ↔ (v ∈ P.leaves ∧ v ∉ S) ∨
        ∃ u ∈ S, ∃ j : Fin p.val, v = u.child j := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    refine ⟨P, by simpa using (Hist.nil (step := Step) P), ?_⟩
    intro v
    simp
  | @insert u S hu ih =>
    have huP := hS (Finset.mem_insert_self u S)
    have sub : S ⊆ P.leaves := fun _ h => hS (Finset.mem_insert_of_mem h)
    let leaf : P.Leaf := ⟨u, huP⟩
    let P' := P.split leaf p.val (arity_pos p)
    have mem (v : Tile) : v ∈ P'.leaves ↔
        (v ∈ P.leaves ∧ v ≠ u) ∨ ∃ j : Fin p.val, v = u.child j :=
      P.mem_split leaf p.val (arity_pos p) v
    have keep : S ⊆ P'.leaves := by
      intro v hv
      exact (mem v).mpr (.inl ⟨sub hv, fun h => hu (h ▸ hv)⟩)
    have outside (j : Fin p.val) : u.child j ∉ S := by
      intro h
      exact hu (eq_parent_of_child huP (sub h) j rfl ▸ h)
    obtain ⟨Q, hist, description⟩ := ih P' keep
    refine ⟨Q, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hu, List.replicate_succ]
      exact .cons ⟨leaf, rfl⟩ hist
    · intro v
      rw [description]
      constructor
      · rintro (⟨hv, hS'⟩ | ⟨w, hw, j, eq⟩)
        · rcases (mem v).mp hv with ⟨hP, hne⟩ | ⟨j, eq⟩
          · exact .inl ⟨hP, by simpa only [Finset.mem_insert, not_or] using And.intro hne hS'⟩
          · exact .inr ⟨u, Finset.mem_insert_self _ _, j, eq⟩
        · exact .inr ⟨w, Finset.mem_insert_of_mem hw, j, eq⟩
      · rintro (⟨hP, hS'⟩ | ⟨w, hw, j, eq⟩)
        · obtain ⟨hne, hstay⟩ := (not_or.mp (fun hh => hS' (Finset.mem_insert.mpr hh)))
          exact .inl ⟨(mem v).mpr (.inl ⟨hP, hne⟩), hstay⟩
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · subst v
            exact .inl ⟨(mem _).mpr (.inr ⟨j, rfl⟩), outside j⟩
          · exact .inr ⟨w, hw, j, eq⟩

noncomputable def double (P : Part) : Part := (refine_set binary P.leaves P (fun _ h => h)).choose

theorem mem_double (P : Part) (v : Tile) :
    v ∈ (double P).leaves ↔ ∃ u ∈ P.leaves, ∃ j : Fin 2, v = u.child j := by
  simpa only [double, binary, and_not_self, false_or] using
    ((refine_set binary P.leaves P (fun _ h => h)).choose_spec.2 v)

theorem matches_double {f : Equiv.Perm ℤ} {P Q : Part} (hm : Matches f P Q) :
    Matches f (double P) (double Q) := by
  constructor
  · intro x hx
    obtain ⟨u, hu, j, rfl⟩ := (mem_double P x).mp hx
    obtain ⟨v, hv, h⟩ := hm.1 u hu
    exact ⟨v.child j, (mem_double Q _).mpr ⟨v, hv, j, rfl⟩, tracks_child h j⟩
  · intro y hy
    obtain ⟨v, hv, j, rfl⟩ := (mem_double Q y).mp hy
    obtain ⟨u, hu, h⟩ := hm.2 v hv
    exact ⟨u.child j, (mem_double P _).mpr ⟨u, hu, j, rfl⟩, tracks_child h j⟩

end OMA.RCWAGrids

/-! Rectangular refinements and transposition of their two Euclidean digit positions. -/

namespace OMA.RCWAGrids

open OMA.RCWAConcrete OMA.RCWAHistory

def kids (u : Tile) (p : Arity) : Finset Tile :=
  Finset.univ.image (fun j : Fin p.val => u.child j)

theorem mem_kids (u : Tile) (p : Arity) (v : Tile) :
    v ∈ kids u p ↔ ∃ j : Fin p.val, v = u.child j := by
  simp only [kids,Finset.mem_image,Finset.mem_univ,true_and]
  exact exists_congr fun _ => eq_comm

theorem card_kids (u : Tile) (p : Arity) : (kids u p).card = p.val := by
  rw [kids,Finset.card_image_of_injective _ (u.child_injective p.val)]
  simp

/-- The new pair of child digits is the Euclidean remainder and quotient of the
original offset by the new first arity. This gives equal tiles, including all negative ranks. -/
theorem grid_swap (u : Tile) (p q : Arity) (i : Fin p.val) (j : Fin q.val) :
    ∃ b : Fin q.val, ∃ a : Fin p.val, (u.child i).child j = (u.child b).child a := by
  let t := i.val + p.val*j.val
  have hq : 0 < q.val := lt_of_lt_of_le (by decide) q.property
  have ht : t < p.val*q.val := calc
    _ < p.val + p.val*j.val := Nat.add_lt_add_right i.isLt _
    _ = p.val*(j.val+1) := by ring
    _ ≤ p.val*q.val := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt j.isLt)
  let b : Fin q.val := ⟨t % q.val,Nat.mod_lt _ hq⟩
  let a : Fin p.val := ⟨t / q.val,(Nat.div_lt_iff_lt_mul hq).2 ht⟩
  have eqN : b.val + q.val*a.val = i.val + p.val*j.val := Nat.mod_add_div t q.val
  have eqZ : (b.val : ℤ) + (q.val : ℤ)*(a.val : ℤ) = 
      (i.val : ℤ) + (p.val : ℤ)*(j.val : ℤ) := by exact_mod_cast eqN
  refine ⟨b,a,Tile.ext ?_ ?_⟩
  · change u.r + (i.val : ℤ)*u.m + (j.val : ℤ)*((p.val : ℤ)*u.m) = 
      u.r + (b.val : ℤ)*u.m + (a.val : ℤ)*((q.val : ℤ)*u.m)
    calc
      _ = u.r + ((i.val : ℤ) + (p.val : ℤ)*(j.val : ℤ))*u.m := by ring
      _ = u.r + ((b.val : ℤ) + (q.val : ℤ)*(a.val : ℤ))*u.m := by rw [eqZ]
      _ = _ := by ring
  · change (q.val : ℤ)*((p.val : ℤ)*u.m) = (p.val : ℤ)*((q.val : ℤ)*u.m)
    ring

/-- Split one leaf into p children, then split each of those children once by q.
The resulting arithmetic partition and its leaves are independent of the order
in which the p second-stage splits were performed. -/
theorem rect_history (P : Part) (u : P.Leaf) (p q : Arity) :
    ∃ Q, Hist Step P (p :: List.replicate p.val q) Q ∧
      ∀ v, v ∈ Q.leaves ↔ (v ∈ P.leaves ∧ v ≠ u.val) ∨
        ∃ i : Fin p.val, ∃ j : Fin q.val, v = (u.val.child i).child j := by
  have hp : 0 < p.val := lt_of_lt_of_le (by decide) p.property
  let P' := P.split u p.val hp
  have mem (v : Tile) : v ∈ P'.leaves ↔
      (v ∈ P.leaves ∧ v ≠ u.val) ∨ ∃ i : Fin p.val, v = u.val.child i :=
    P.mem_split u p.val hp v
  have hS : kids u.val p ⊆ P'.leaves := fun v hv =>
    (mem v).2 (Or.inr ((mem_kids u.val p v).1 hv))
  obtain ⟨Q,hist,desc⟩ := refine_set q (kids u.val p) P' hS
  refine ⟨Q,.cons ⟨u,rfl⟩ (by simpa only [card_kids] using hist),?_⟩
  intro v
  rw [desc]
  constructor
  · rintro (⟨hv,notKid⟩ | ⟨w,hw,j,eq⟩)
    · rcases (mem v).1 hv with old | kid
      · exact Or.inl old
      · exact False.elim (notKid ((mem_kids u.val p v).2 kid))
    · obtain ⟨i,rfl⟩ := (mem_kids u.val p w).1 hw
      exact Or.inr ⟨i,j,eq⟩
  · rintro (⟨hv,ne⟩ | ⟨i,j,rfl⟩)
    · refine Or.inl ⟨(mem v).2 (Or.inl ⟨hv,ne⟩),?_⟩
      intro kid
      obtain ⟨i,eq⟩ := (mem_kids u.val p v).1 kid
      let w : P.Leaf := ⟨v,hv⟩
      have hne : u ≠ w := fun h => ne (congrArg Subtype.val h).symm
      exact P.child_ne_other hne i eq.symm
    · exact Or.inr ⟨u.val.child i,(mem_kids u.val p _).2 ⟨i,rfl⟩,j,rfl⟩

end OMA.RCWAGrids

/-! Compatibility of global binary refinement with single splits, and rectangular
refinements that preserve the prescribed integer permutation. -/

namespace OMA.RCWAGrids

open OMA.RCWAConcrete OMA.RCWAHistory

theorem wide_double_root : RCWALaws.Wide (double Part.root) := by
  have h : kids Tile.root binary ⊆ (double Part.root).leaves := by
    intro v hv
    obtain ⟨j, rfl⟩ := (mem_kids Tile.root binary v).mp hv
    exact (mem_double _ _).mpr ⟨_, Part.rootLeaf.property, j, rfl⟩
  have hc := Finset.card_le_card h
  rwa [card_kids] at hc

/-- After every old leaf has been halved, a p-split is two p-splits,
one in each half of the original leaf. -/
theorem split_double {p : Arity} {P Q : Part} (hs : Step p P Q) :
    Hist Step (double P) [p,p] (double Q) := by
  classical
  obtain ⟨u, rfl⟩ := hs
  let hp : 0 < p.val := lt_of_lt_of_le (by decide) p.property
  let R := P.split u p.val hp
  have memR := P.mem_split u p.val hp
  let S := kids u.val binary
  have memS (w : Tile) : w ∈ S ↔ ∃ i : Fin 2, w = u.val.child i := mem_kids _ _ _
  have sub : S ⊆ (double P).leaves := by
    intro w hw
    obtain ⟨i, rfl⟩ := (memS w).mp hw
    exact (mem_double P _).mpr ⟨u.val, u.property, i, rfl⟩
  obtain ⟨G, hist, spec⟩ := refine_set p S (double P) sub
  have eq : G = double R := by
    apply OMA.RCWAConcrete.Part.ext
    ext x
    rw [spec, mem_double R x]
    constructor
    · rintro (⟨hx, hS⟩ | ⟨w, hw, j, rfl⟩)
      · obtain ⟨a, ha, i, rfl⟩ := (mem_double P x).mp hx
        have other : a ≠ u.val := by
          intro e
          exact hS ((memS _).mpr ⟨i, e ▸ rfl⟩)
        exact ⟨a, (memR a).mpr (.inl ⟨ha, other⟩), i, rfl⟩
      · obtain ⟨b, rfl⟩ := (memS w).mp hw
        obtain ⟨i, k, e⟩ := grid_swap u.val binary p b j
        exact ⟨u.val.child i, (memR _).mpr (.inr ⟨i, rfl⟩), k, e⟩
    · rintro ⟨a, ha, t, rfl⟩
      rcases (memR a).mp ha with ⟨ha, other⟩ | ⟨i, rfl⟩
      · refine .inl ⟨(mem_double P _).mpr ⟨a, ha, t, rfl⟩, ?_⟩
        intro h
        obtain ⟨j, eq⟩ := (memS _).mp h
        exact other (parents_eq_of_child_eq ha u.property t j eq)
      · obtain ⟨j, k, eq⟩ := grid_swap u.val p binary i t
        exact .inr ⟨u.val.child j, (memS _).mpr ⟨j, rfl⟩, k, eq⟩
  have card : S.card = 2 := card_kids _ binary
  have hh : Hist Step (double P) [p,p] G := by simpa [card] using hist
  exact eq ▸ hh

private def Rectangle (P : Part) (u : P.Leaf) (p q : Arity) (R : Part) : Prop :=
  ∀ x, x ∈ R.leaves ↔ (x ∈ P.leaves ∧ x ≠ u.val) ∨
    ∃ i : Fin p.val, ∃ j : Fin q.val, x = (u.val.child i).child j

private theorem matching_out {f : Equiv.Perm ℤ} {P Q A B : Part} {u : P.Leaf} {v : Q.Leaf}
    {p q : Arity} (hm : Matches f P Q) (uv : Tracks f u.val v.val)
    (ha : Rectangle P u p q A) (hb : Rectangle Q v q p B) :
    ∀ x ∈ A.leaves, ∃ y ∈ B.leaves, Tracks f x y := by
  intro x hx
  rcases (ha x).mp hx with ⟨hx, diff⟩ | ⟨i, j, rfl⟩
  · obtain ⟨y, hy, xy⟩ := hm.1 x hx
    have other : y ≠ v.val := by
      intro eq
      have same := f.injective ((xy 0).trans (eq ▸ (uv 0).symm))
      have leaf : (⟨x, hx⟩ : P.Leaf) = u :=
        P.leaf_eq_of_mem (x.atRank_mem 0) (same ▸ u.val.atRank_mem 0)
      exact diff (congrArg Subtype.val leaf)
    exact ⟨y, (hb y).mpr (.inl ⟨hy, other⟩), xy⟩
  · obtain ⟨b, a, eq⟩ := grid_swap v.val p q i j
    exact ⟨(v.val.child i).child j, (hb _).mpr (.inr ⟨b, a, eq⟩),
      RCWALaws.tracks_child (RCWALaws.tracks_child uv i) j⟩

theorem paired_grid_outer {f : Equiv.Perm ℤ} (p : Arity) (P Q : Part) (hm : Matches f P Q) :
    ∃ A B, Hist Step P (gridOuter p) A ∧ Hist Step Q (gridInner p) B ∧ Matches f A B := by
  obtain ⟨u, hu, _⟩ := P.cover 0
  obtain ⟨v, hv, uv⟩ := hm.1 u hu
  let a : P.Leaf := ⟨u, hu⟩
  let b : Q.Leaf := ⟨v, hv⟩
  obtain ⟨A, sA, hA⟩ := rect_history P a p binary
  obtain ⟨B, sB, hB⟩ := rect_history Q b binary p
  refine ⟨A, B, sA, sB, matching_out (u := a) (v := b) hm uv hA hB, ?_⟩
  intro y hy
  obtain ⟨x, hx, yx⟩ := matching_out (u := b) (v := a) hm.symm uv.symm hB hA y hy
  exact ⟨x, hx, by simpa using yx.symm⟩

theorem paired_grid_inner {f : Equiv.Perm ℤ} (p : Arity) (P Q : Part) (hm : Matches f P Q) :
    ∃ A B, Hist Step P (gridInner p) A ∧ Hist Step Q (gridOuter p) B ∧ Matches f A B := by
  obtain ⟨B, A, hB, hA, h⟩ := paired_grid_outer p Q P hm.symm
  exact ⟨A, B, hA, hB, by simpa using h.symm⟩

/-- A prescribed canonical leaf matching between two split trees belongs to the
class-transposition group. Both trees start at the partition with one leaf. -/
theorem membership_of_presentations {f : Equiv.Perm ℤ} {P Q : Part} {ps qs : List Arity}
    (hP : Hist Step Part.root ps P) (hQ : Hist Step Part.root qs Q) (hm : Matches f P Q) :
    f ∈ OMA.S_mo_112469.classTranspositionGroup := by
  have grow := RCWALaws.equal_growth_of_matches hP hQ hm
  obtain ⟨A, B, fmatch, ct⟩ :=
    realize_refinements RCWALaws.laws Part.root double wide_double_root split_double
      (Matches f) matches_double paired_grid_outer paired_grid_inner hP hQ grow hm
  exact mem_of_matches_of_ctEquiv fmatch ct

end OMA.RCWAGrids

namespace OMA.RCWANormalized

open OMA.S_mo_112469 OMA.RCWAForward

/-- One normalized affine branch for each residue of the source modulus. -/
structure BranchTable (f : Equiv.Perm ℤ) where
  width : ℕ
  width_pos : 0 < width
  slope : Fin width → ℕ
  offset : Fin width → ℕ
  offset_lt : ∀ i, offset i < slope i
  eval : ∀ (i : Fin width) (k : ℤ),
    f ((i.val : ℤ) + k * width) = offset i + k * slope i

theorem normalizedBranches {f : Equiv.Perm ℤ} (hf : IsResidueClassWiseAffine f)
    (hsign : ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) : Nonempty (BranchTable f) := by
  obtain ⟨m, hm, branch⟩ := canonical_branches hf hsign
  have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.le
  have hwidth : 0 < m.toNat := by omega
  have per (i : Fin m.toNat) := branch i.val (by positivity) (by
    have hw : (i.val : ℤ) < m.toNat := by exact_mod_cast i.isLt
    simpa only [hcast] using hw)
  choose a b hb hab hval using per
  refine ⟨{
    width := m.toNat
    width_pos := hwidth
    slope := fun i => (a i).toNat
    offset := fun i => (b i).toNat
    offset_lt := ?_
    eval := ?_ }⟩
  · intro i
    have := hb i
    have := hab i
    omega
  · intro i k
    have ha : 0 ≤ a i := (hb i).trans (hab i).le
    simpa [hcast, Int.toNat_of_nonneg (hb i), Int.toNat_of_nonneg ha, mul_comm, add_comm]
      using hval i k

variable {f : Equiv.Perm ℤ}

namespace BranchTable

def period (T : BranchTable f) : ℕ := 2 * ∏ i, T.slope i

def factor (T : BranchTable f) (i : Fin T.width) : ℕ := T.period / T.slope i

theorem slope_pos (T : BranchTable f) (i : Fin T.width) : 0 < T.slope i :=
  (Nat.zero_le _).trans_lt (T.offset_lt i)

theorem product_pos (T : BranchTable f) : 0 < ∏ i, T.slope i :=
  Finset.prod_pos fun i _ => T.slope_pos i

theorem period_ge_two (T : BranchTable f) : 2 ≤ T.period := by
  have := T.product_pos
  unfold period
  omega

theorem period_pos (T : BranchTable f) : 0 < T.period := by
  have := T.period_ge_two
  omega

theorem factor_mul (T : BranchTable f) (i : Fin T.width) : T.factor i * T.slope i = T.period :=
  Nat.div_mul_cancel (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem T.slope (Finset.mem_univ i)) _)

theorem factor_ge_two (T : BranchTable f) (i : Fin T.width) : 2 ≤ T.factor i := by
  have hp := T.slope_pos i
  have hd : T.slope i ∣ ∏ j, T.slope j := Finset.dvd_prod_of_mem T.slope (Finset.mem_univ i)
  have hle := Nat.le_of_dvd T.product_pos hd
  exact (Nat.le_div_iff_mul_le hp).2 (Nat.mul_le_mul_left 2 hle)

theorem factor_pos (T : BranchTable f) (i : Fin T.width) : 0 < T.factor i := by
  by_contra! hz
  have h := T.factor_mul i
  rw [Nat.eq_zero_of_le_zero hz, zero_mul] at h
  exact (Nat.ne_of_gt T.period_pos) h.symm

def targetResidue (T : BranchTable f) (i : Fin T.width) (j : Fin (T.factor i)) : ℕ :=
  T.offset i + j.val * T.slope i

theorem targetResidue_lt (T : BranchTable f) (i : Fin T.width) (j : Fin (T.factor i)) :
    T.targetResidue i j < T.period := by
  calc
    T.offset i + j.val * T.slope i < T.slope i + j.val * T.slope i :=
      Nat.add_lt_add_right (T.offset_lt i) _
    _ = (j.val + 1) * T.slope i := by ring
    _ ≤ T.factor i * T.slope i := Nat.mul_le_mul_right _ j.isLt
    _ = T.period := T.factor_mul i

theorem eval_refined (T : BranchTable f) (i : Fin T.width) (j : Fin (T.factor i)) (k : ℤ) :
    f ((i.val : ℤ) + j.val * (T.width : ℤ) + k * ((T.width : ℤ) * T.factor i)) = 
      T.targetResidue i j + k * T.period := by
  have hprod : (T.factor i : ℤ) * T.slope i = T.period := by exact_mod_cast T.factor_mul i
  calc
    _ = f ((i.val : ℤ) + ((j.val : ℤ) + k * T.factor i) * T.width) := congrArg f (by ring)
    _ = T.offset i + ((j.val : ℤ) + k * T.factor i) * T.slope i := T.eval i _
    _ = _ := by unfold targetResidue; push_cast; rw [← hprod]; ring

theorem decompose (T : BranchTable f) (z : ℤ) :
    ∃ (i : Fin T.width) (k : ℤ), z = (i.val : ℤ) + k * T.width := by
  have hw : 0 < (T.width : ℤ) := by exact_mod_cast T.width_pos
  have hn := Int.emod_nonneg z hw.ne'
  have hl := Int.emod_lt_of_pos z hw
  refine ⟨⟨(z % (T.width : ℤ)).toNat, by omega⟩, z / T.width, ?_⟩
  simpa only [Int.toNat_of_nonneg hn] using (Int.emod_add_ediv_mul z (T.width : ℤ)).symm

theorem targetResidue_surjective (T : BranchTable f) (y : Fin T.period) :
    ∃ (i : Fin T.width) (j : Fin (T.factor i)), T.targetResidue i j = y.val := by
  obtain ⟨i, k, hk⟩ := T.decompose (f.symm y.val)
  have hy := congrArg f hk
  rw [Equiv.apply_symm_apply, T.eval] at hy
  have hs : 0 < (T.slope i : ℤ) := by exact_mod_cast T.slope_pos i
  have hb : (T.offset i : ℤ) < T.slope i := by exact_mod_cast T.offset_lt i
  have hprod : (T.factor i : ℤ) * T.slope i = T.period := by exact_mod_cast T.factor_mul i
  have hylt : (y.val : ℤ) < T.period := by exact_mod_cast y.isLt
  have hknonneg : 0 ≤ k := by
    by_contra! hneg
    have h := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) hs.le
    linarith
  have hklt : k < T.factor i := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_right h hs.le
    linarith
  refine ⟨i, ⟨k.toNat, by omega⟩, ?_⟩
  change T.offset i + k.toNat * T.slope i = y.val
  exact_mod_cast (show (T.offset i : ℤ) + (k.toNat : ℤ) * T.slope i = y.val by
    simpa [Int.toNat_of_nonneg hknonneg] using hy.symm)

end BranchTable

end OMA.RCWANormalized

namespace OMA.RCWANormalized

open OMA.S_mo_112469 OMA.RCWAConcrete OMA.RCWAHistory OMA.RCWALaws

private theorem uniformHistory (n : ℕ) (hn : 0 < n) :
    ∃ ps, Hist Step Part.root ps (Part.uniform n hn) := by
  by_cases he : n = 1
  · subst n
    rw [Part.uniform_one]
    exact ⟨[], .nil _⟩
  · let p : Arity := ⟨n, by omega⟩
    exact ⟨[p], Hist.one (show Step p Part.root (Part.uniform n hn) from ⟨Part.rootLeaf, rfl⟩)⟩

/-- Refine a finite selection of original leaves, using the assigned arity at each leaf. -/
private theorem splitByArity (arity : Tile → Arity) (S : Finset Tile) (P : Part)
    (hS : S ⊆ P.leaves) :
    ∃ (Q : Part) (ps : List Arity), Hist Step P ps Q ∧
      ∀ v, v ∈ Q.leaves ↔ (v ∈ P.leaves ∧ v ∉ S) ∨
        ∃ u ∈ S, ∃ j : Fin (arity u).val, v = u.child j := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    refine ⟨P, [], .nil P, ?_⟩
    intro v
    simp
  | @insert u S hu ih =>
    have huP := hS (Finset.mem_insert_self u S)
    have hSP : S ⊆ P.leaves := fun _ h => hS (Finset.mem_insert_of_mem h)
    let leaf : P.Leaf := ⟨u, huP⟩
    have hpos : 0 < (arity u).val := lt_of_lt_of_le (by decide) (arity u).property
    let Q := P.split leaf (arity u).val hpos
    have memQ (v : Tile) : v ∈ Q.leaves ↔
        (v ∈ P.leaves ∧ v ≠ u) ∨ ∃ j : Fin (arity u).val, v = u.child j :=
      P.mem_split leaf _ hpos v
    have keep : S ⊆ Q.leaves := by
      intro v hv
      exact (memQ v).2 (.inl ⟨hSP hv, fun eq => hu (eq ▸ hv)⟩)
    have outside (j : Fin (arity u).val) : u.child j ∉ S := by
      intro childMem
      let v : P.Leaf := ⟨u.child j, hSP childMem⟩
      have hne : leaf ≠ v := by
        intro h
        have eq : u = u.child j := congrArg Subtype.val h
        exact hu (eq.symm ▸ childMem)
      exact P.child_ne_other hne j rfl
    obtain ⟨R, ps, hist, memR⟩ := ih Q keep
    refine ⟨R, arity u :: ps, .cons ⟨leaf, rfl⟩ hist, ?_⟩
    intro v
    rw [memR]
    constructor
    · rintro (⟨hv, hvS⟩ | ⟨w, hw, j, hj⟩)
      · rcases (memQ v).1 hv with ⟨old, hne⟩ | ⟨j, hj⟩
        · exact .inl ⟨old, by simpa only [Finset.mem_insert, not_or] using And.intro hne hvS⟩
        · exact .inr ⟨u, Finset.mem_insert_self _ _, j, hj⟩
      · exact .inr ⟨w, Finset.mem_insert_of_mem hw, j, hj⟩
    · rintro (⟨old, hv⟩ | ⟨w, hw, j, hj⟩)
      · obtain ⟨hne, hstay⟩ := not_or.mp (fun h => hv (Finset.mem_insert.mpr h))
        exact .inl ⟨(memQ v).2 (.inl ⟨old, hne⟩), hstay⟩
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · subst v
          exact .inl ⟨(memQ _).2 (.inr ⟨j, rfl⟩), outside j⟩
        · exact .inr ⟨w, hw, j, hj⟩

variable {f : Equiv.Perm ℤ}

namespace BranchTable

private def sourceIndex (T : BranchTable f) (u : Tile) : Fin T.width :=
  ⟨u.r.toNat % T.width, Nat.mod_lt _ T.width_pos⟩

private theorem sourceIndex_child (T : BranchTable f) (i : Fin T.width) :
    T.sourceIndex (Tile.root.child i) = i := by
  apply Fin.ext
  simp [sourceIndex, Tile.child, Tile.root, Nat.mod_eq_of_lt i.isLt]

private def assignedArity (T : BranchTable f) (u : Tile) : Arity :=
  ⟨T.factor (T.sourceIndex u), T.factor_ge_two _⟩

private theorem child_cast {p q : ℕ} (h : p = q) (u : Tile) (j : Fin p) :
    u.child (Fin.cast h j) = u.child j := by
  subst q
  rfl

private theorem sourceHistory (T : BranchTable f) :
    ∃ (P : Part) (ps : List Arity), Hist Step Part.root ps P ∧
      ∀ u, u ∈ P.leaves ↔ ∃ (i : Fin T.width) (j : Fin (T.factor i)),
        u = (Tile.root.child i).child j := by
  let U := Part.uniform T.width T.width_pos
  obtain ⟨qs, hU⟩ := uniformHistory T.width T.width_pos
  obtain ⟨P, rs, hP, hdesc⟩ := splitByArity T.assignedArity U.leaves U (fun _ h => h)
  refine ⟨P, qs ++ rs, hU.append hP, ?_⟩
  intro u
  have hmem : u ∈ P.leaves ↔ ∃ v ∈ U.leaves,
      ∃ j : Fin (T.assignedArity v).val, u = v.child j := by
    simpa only [and_not_self, false_or] using hdesc u
  rw [hmem]
  constructor
  · rintro ⟨v, hv, j, hj⟩
    obtain ⟨i, rfl⟩ := (Part.mem_uniform T.width T.width_pos v).1 hv
    have ha : (T.assignedArity (Tile.root.child i)).val = T.factor i :=
      congrArg T.factor (T.sourceIndex_child i)
    exact ⟨i, Fin.cast ha j, hj.trans (child_cast ha _ j).symm⟩
  · rintro ⟨i, j, hj⟩
    have ha : (T.assignedArity (Tile.root.child i)).val = T.factor i :=
      congrArg T.factor (T.sourceIndex_child i)
    exact ⟨Tile.root.child i, (Part.mem_uniform T.width T.width_pos _).2 ⟨i, rfl⟩,
      Fin.cast ha.symm j, hj.trans (child_cast ha.symm _ j).symm⟩

private def targetIndex (T : BranchTable f) (i : Fin T.width) (j : Fin (T.factor i)) :
    Fin T.period := ⟨T.targetResidue i j, T.targetResidue_lt i j⟩

private theorem refinedTracks (T : BranchTable f) (i : Fin T.width) (j : Fin (T.factor i)) :
    Tracks f ((Tile.root.child i).child j) (Tile.root.child (T.targetIndex i j)) := by
  intro k
  simp only [Tile.child_atRank, Tile.root_atRank]
  calc
    _ = f ((i.val : ℤ) + j.val * (T.width : ℤ) + k * ((T.width : ℤ) * T.factor i)) :=
      congrArg f (by ring)
    _ = _ := T.eval_refined i j k

/-- Both partitions have genuine split histories from the root, and the prescribed
permutation identifies their leaves at every (possibly negative) rank. -/
theorem presentation (T : BranchTable f) :
    ∃ (P Q : Part) (ps qs : List Arity), Hist Step Part.root ps P ∧
      Hist Step Part.root qs Q ∧ Matches f P Q := by
  obtain ⟨P, ps, hP, source⟩ := T.sourceHistory
  obtain ⟨qs, hQ⟩ := uniformHistory T.period T.period_pos
  refine ⟨P, Part.uniform T.period T.period_pos, ps, qs, hP, hQ, ?_⟩
  constructor
  · intro u hu
    obtain ⟨i, j, rfl⟩ := (source u).1 hu
    exact ⟨_, (Part.mem_uniform T.period T.period_pos _).2 ⟨T.targetIndex i j, rfl⟩,
      T.refinedTracks i j⟩
  · intro v hv
    obtain ⟨y, rfl⟩ := (Part.mem_uniform T.period T.period_pos v).1 hv
    obtain ⟨i, j, hy⟩ := T.targetResidue_surjective y
    have he : T.targetIndex i j = y := Fin.ext hy
    exact ⟨_, (source _).2 ⟨i, j, rfl⟩, he ▸ T.refinedTracks i j⟩

end BranchTable

theorem normalizedPresentation {f : Equiv.Perm ℤ} (hf : IsResidueClassWiseAffine f)
    (hsign : ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) :
    ∃ (P Q : Part) (ps qs : List Arity), Hist Step Part.root ps P ∧
      Hist Step Part.root qs Q ∧ Matches f P Q := by
  obtain ⟨T⟩ := normalizedBranches hf hsign
  exact T.presentation

end OMA.RCWANormalized

theorem OMA.solution : type_of% @OMA.S_mo_112469.main := by
  intro f
  constructor
  · exact OMA.RCWAForward.forward
  · rintro ⟨hf, hsign⟩
    obtain ⟨P, Q, ps, qs, hP, hQ, hm⟩ := OMA.RCWANormalized.normalizedPresentation hf hsign
    exact OMA.RCWAGrids.membership_of_presentations hP hQ hm
