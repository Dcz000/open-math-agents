import OMAStatements.S_mo_112469

/-!
# Localizing Kohl's class-transposition question to the odd integers

A class transposition preserves sign, is residue-class-wise affine, and is its own inverse.
These properties of the generators give the necessary direction of Kohl's question.

For the converse, refine a branch on the odd integers until its source and image classes
are disjoint, or use the branch directly if it already acts identically. One class
transposition then makes this odd progression pointwise fixed. Conjugating by the swap
of that progression with the even integers makes every even integer fixed. The two
hypotheses isolate the factorization of localized involutions and generation by them.
-/

-- Credit: @Dcz000
namespace OMA.R_mo_112469_R1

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

private theorem forward {f : Equiv.Perm ℤ} (hf : f ∈ classTranspositionGroup) :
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


/-- Swap disjoint classes term by term, fixing their complement. -/
theorem swap_classes {r s m n : ℤ} (hr : 0 ≤ r) (hrm : r < m) (hs : 0 ≤ s) (hsn : s < n)
    (hd : Disjoint (residueClass r m) (residueClass s n)) :
    ∃ τ ∈ classTranspositionGroup, (∀ k : ℤ, τ (r+k*m) = s+k*n ∧ τ (s+k*n) = r+k*m) ∧
      ∀ x : ℤ, x ∉ residueClass r m → x ∉ residueClass s n → τ x = x := by
  classical
  let move (x : ℤ) := if x ∈ residueClass r m then s+((x-r)/m)*n else
    if x ∈ residueClass s n then r+((x-s)/n)*m else x
  have left (k : ℤ) : move (r+k*m) = s+k*n := by
    have hmem : r+k*m ∈ residueClass r m := ⟨k,rfl⟩
    simp only [move,if_pos hmem]
    rw [show r+k*m-r = k*m by ring,Int.mul_ediv_cancel _ (by omega : m ≠ 0)]
  have right (k : ℤ) : move (s+k*n) = r+k*m := by
    have hmem : s+k*n ∈ residueClass s n := ⟨k,rfl⟩
    have hnot : s+k*n ∉ residueClass r m := fun hh => Set.disjoint_left.mp hd hh hmem
    simp only [move,if_neg hnot,if_pos hmem]
    rw [show s+k*n-s = k*n by ring,Int.mul_ediv_cancel _ (by omega : n ≠ 0)]
  have fixed (x : ℤ) (hr' : x ∉ residueClass r m) (hs' : x ∉ residueClass s n) :
      move x = x := by simp [move,hr',hs']
  have inv (x : ℤ) : move (move x) = x := by
    by_cases h1 : x ∈ residueClass r m
    · obtain ⟨k,rfl⟩ := h1; rw [left,right]
    by_cases h2 : x ∈ residueClass s n
    · obtain ⟨k,rfl⟩ := h2; rw [right,left]
    · rw [fixed x h1 h2,fixed x h1 h2]
  let τ : Equiv.Perm ℤ := ⟨move,move,inv,inv⟩
  have hτ : IsClassTransposition τ := ⟨r,s,m,n,hr,hrm,hs,hsn,hd,
    fun k => ⟨left k,right k⟩,fixed⟩
  exact ⟨τ,Subgroup.subset_closure hτ,(fun k => ⟨left k,right k⟩),fixed⟩

private theorem separated {r s L m n : ℤ} (hr : 0 ≤ r) (hrL : r < L) (hs : 0 ≤ s) (hsL : s < L)
    (hne : r ≠ s) : Disjoint (residueClass r (L*m)) (residueClass s (L*n)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,hi⟩ ⟨j,hj⟩
  apply hne
  have he : r+(i*m)*L = s+(j*n)*L := by
    calc r+(i*m)*L = r+i*(L*m) := by ring
      _ = s+j*(L*n) := hi.trans hj.symm
      _ = s+(j*n)*L := by ring
  have := congrArg (fun z : ℤ => z%L) he
  simpa [Int.emod_eq_of_lt hr hrL,Int.emod_eq_of_lt hs hsL] using this

private theorem odd_even {r m : ℤ} (hr : r%2 = 1) (hm : 2 ∣ m) :
    Disjoint (residueClass r m) (residueClass 0 2) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,hi⟩ ⟨k,hk⟩
  obtain ⟨z,rfl⟩ := hm
  have he : r+2*(i*z) = 2*k := by
    calc r+2*(i*z) = r+i*(2*z) := by ring
      _ = 0+k*2 := hi.trans hk.symm
      _ = 2*k := by ring
  omega

/-- A class transposition can arrange that a whole odd progression is fixed. -/
private theorem fixed_progression {f : Equiv.Perm ℤ} (hf : IsResidueClassWiseAffine f)
    (hsign : ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) :
    ∃ τ ∈ classTranspositionGroup, ∃ r m : ℤ, 0 ≤ r ∧ r < m ∧ r%2 = 1 ∧ 2 ∣ m ∧
      ∀ k : ℤ, (τ*f) (r+k*m) = r+k*m := by
  obtain ⟨m,hm,Hf⟩ := hf
  obtain ⟨c,hc⟩ := extend_branch hm Hf 1
  let M := 2*m
  let a := 2*c
  let b := f 1
  have hM : 1 < M := by dsimp [M];omega
  have hb : 0 ≤ b := (hsign 1).2 (by decide)
  have branch (k : ℤ) : f (1+k*M) = b+k*a := by
    dsimp [M,a,b];rw [show 1+k*(2*m) = 1+(2*k)*m by ring,hc];ring
  have hba : b < a := by
    have he := branch (-1)
    have hneg := (hsign (1+(-1)*M)).not.mpr (by simp;omega)
    simp at he hneg; omega
  by_cases fixed : b = 1 ∧ a = M
  · refine ⟨1,classTranspositionGroup.one_mem,1,M,by decide,hM,by decide,⟨m,rfl⟩,?_⟩
    intro k; change f (1+k*M) = 1+k*M;rw [branch,fixed.1,fixed.2]
  obtain ⟨j,hj,hneq⟩ : ∃ j : ℤ, (j = 0 ∨ j = 1) ∧ 1+j*M ≠ b+j*a := by
    by_cases hh : b = 1
    · refine ⟨1,Or.inr rfl,?_⟩;simp [hh];omega
    · exact ⟨0,Or.inl rfl,by simp; omega⟩
  let R := 1+j*M
  let S := b+j*a
  let L := R+S+2
  have hR : 0 ≤ R := by rcases hj with rfl|rfl <;> dsimp [R] <;> omega
  have hS : 0 ≤ S := by rcases hj with rfl|rfl <;> dsimp [S] <;> omega
  have hRL : R < L := by dsimp [L];omega
  have hSL : S < L := by dsimp [L];omega
  have hRM : R < L*M := hRL.trans_le (le_mul_of_one_le_right (by omega) (by omega))
  have hSa : S < L*a := hSL.trans_le (le_mul_of_one_le_right (by omega) (by omega))
  obtain ⟨τ,hτ,hswap,_⟩ := swap_classes hR hRM hS hSa (separated hR hRL hS hSL hneq)
  have hodd : R%2 = 1 := by rcases hj with rfl|rfl <;> dsimp [R,M] <;> omega
  refine ⟨τ,hτ,R,L*M,hR,hRM,hodd,⟨L*m,by dsimp [M];ring⟩,?_⟩
  intro k
  change τ (f (R+k*(L*M))) = R+k*(L*M)
  have he : f (R+k*(L*M)) = S+k*(L*a) := by
    rw [show R+k*(L*M) = 1+(j+k*L)*M by dsimp [R];ring,branch]
    dsimp [S];ring
  rw [he,(hswap k).2]


private theorem localize {f : Equiv.Perm ℤ} (hf : IsResidueClassWiseAffine f)
    (hsign : ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) :
    ∃ g : Equiv.Perm ℤ, IsResidueClassWiseAffine g ∧ (∀ x : ℤ, 0 ≤ g x ↔ 0 ≤ x) ∧
      (∀ k : ℤ, g (2*k) = 2*k) ∧ (g ∈ classTranspositionGroup ↔ f ∈ classTranspositionGroup) := by
  obtain ⟨τ,hτ,r,m,hr,hrm,hr2,hm2,hfixed⟩ := fixed_progression hf hsign
  obtain ⟨κ,hκ,hswap,_⟩ := swap_classes hr hrm (by decide : (0:ℤ) ≤ 0) (by decide : (0:ℤ) < 2)
    (odd_even hr2 hm2)
  let g := κ*(τ*f)*κ
  obtain ⟨hτa,hτs⟩ := forward hτ
  obtain ⟨hκa,hκs⟩ := forward hκ
  refine ⟨g,affine_mul (affine_mul hκa (affine_mul hτa hf)) hκa,?_,?_,?_⟩
  · intro x
    exact (hκs _).trans ((hτs _).trans ((hsign _).trans (hκs x)))
  · intro k
    change κ ((τ*f) (κ (2*k))) = 2*k
    rw [show 2*k = 0+k*2 by ring,(hswap k).2,hfixed k,(hswap k).1]
  · change κ*(τ*f)*κ ∈ classTranspositionGroup ↔ f ∈ classTranspositionGroup
    rw [classTranspositionGroup.mul_mem_cancel_right hκ,classTranspositionGroup.mul_mem_cancel_left hκ,
      classTranspositionGroup.mul_mem_cancel_left hτ]

def H1 : Prop := ∀ g : Equiv.Perm ℤ, IsResidueClassWiseAffine g → (∀ x : ℤ, 0 ≤ g x ↔ 0 ≤ x) →
  (∀ k : ℤ, g (2*k) = 2*k) → g*g = 1 → g ∈ classTranspositionGroup

def H2 : Prop := ∀ f : Equiv.Perm ℤ, IsResidueClassWiseAffine f → (∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) →
  (∀ k : ℤ, f (2*k) = 2*k) → f ∈ Subgroup.closure {g : Equiv.Perm ℤ |
    IsResidueClassWiseAffine g ∧ (∀ x : ℤ, 0 ≤ g x ↔ 0 ≤ x) ∧ (∀ k : ℤ, g (2*k) = 2*k) ∧ g*g = 1}

theorem main : H1 → H2 → type_of% @OMA.S_mo_112469.main := by
  intro hinvol hgenerate f
  constructor
  · exact forward
  · rintro ⟨hf,hs⟩
    obtain ⟨g,hg,hgs,hfix,hmem⟩ := localize hf hs
    apply hmem.mp
    have inc : Subgroup.closure {x : Equiv.Perm ℤ | IsResidueClassWiseAffine x ∧
        (∀ z : ℤ, 0 ≤ x z ↔ 0 ≤ z) ∧ (∀ k : ℤ, x (2*k) = 2*k) ∧ x*x = 1} ≤ classTranspositionGroup := by
      apply (Subgroup.closure_le classTranspositionGroup).mpr
      intro x hx
      exact hinvol x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    exact inc (hgenerate g hg hgs hfix)


end OMA.R_mo_112469_R1
