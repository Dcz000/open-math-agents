import OMAStatements.S_mo_109191
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Positive closure rules for families of Gδ sets

On the underlying set of reals let C consist of all finite sets and sets with
countable complement. If C were exactly the Gδ family of a topology, every
point would be an isolated point of that topology. This contradicts C's
omission of countably infinite sets with uncountable complement.

Nevertheless, any finite list of nonmembers of C can be excluded simultaneously
from the Gδ family of a single Polish topology containing C. An uncountable Fσ
subset of a Polish space contains a copy of Cantor space. For the remaining
exclusions, use the finite atom partition of the reals to construct disjoint
components on each of which the excluded set is exactly the rational points
in a transported real topology. The Baire category theorem makes it non-Gδ.

NicholasWierenga proposed the finite-or-cocountable witness and the simultaneous
clopen-component construction in project note 617704, and reported Lean checks
for the singletons and small-complement arguments. The selection proof below
uses the infinite pigeonhole principle on the finite membership patterns.

Source: https://mathoverflow.net/questions/109191
-/

-- Credit: @Dcz000

namespace OMA.GDeltaCounter

open Set

def family (X : Type) : Set (Set X) := {s | s.Finite ∨ sᶜ.Countable}

theorem family_polish {X : Type} [TopologicalSpace X] [PolishSpace X] {s : Set X}
    (hs : s ∈ family X) : IsGδ s := by
  rcases hs with h | h
  · exact h.isGδ
  · simpa only [compl_compl] using h.isGδ_compl

private theorem uncountable_complement {X : Type} [Uncountable X] {s : Set X}
    (hs : s.Countable) : ¬ sᶜ.Countable := by
  intro hc
  exact Set.not_countable_univ (α := X) (by simpa only [union_compl_self] using hs.union hc)

private theorem t1_of_singleton_gdelta {X : Type} [TopologicalSpace X]
    (sing : ∀ x : X, IsGδ ({x} : Set X)) : T1Space X := by
  refine t1Space_iff_exists_open.mpr ?_
  intro x y hxy
  obtain ⟨U, hU, heq⟩ := (sing x).eq_iInter_nat
  have hx : x ∈ ⋂ n, U n := by rw [← heq]; exact mem_singleton x
  have hy : y ∉ ⋂ n, U n := by rw [← heq]; exact hxy.symm
  obtain ⟨n, hn⟩ := not_forall.mp fun hall => hy (mem_iInter.mpr hall)
  exact ⟨U n, hU n, mem_iInter.mp hx n, hn⟩

private theorem discrete_of_family {X : Type} [TopologicalSpace X] [Uncountable X]
    (h : ∀ s : Set X, s ∈ family X ↔ IsGδ s) : DiscreteTopology X := by
  have sing (x : X) : IsGδ ({x} : Set X) := (h _).mp (Or.inl (finite_singleton x))
  let : T1Space X := t1_of_singleton_gdelta sing
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨U, hU, heq⟩ := (sing x).eq_iInter_nat
  have hx : x ∈ ⋂ n, U n := by rw [← heq]; exact mem_singleton x
  have hfinite : ∃ n, (U n).Finite := by
    by_contra hall
    have hc (n : ℕ) : (U n)ᶜ.Countable :=
      ((h _).mpr (hU n).isGδ).resolve_left (fun hf => hall ⟨n, hf⟩)
    apply uncountable_complement (countable_singleton x)
    rw [heq, compl_iInter]
    exact countable_iUnion hc
  obtain ⟨n, hn⟩ := hfinite
  exact isOpen_singleton_of_finite_mem_nhds x ((hU n).mem_nhds (mem_iInter.mp hx n)) hn

theorem not_realizable : ¬ OMA.S_mo_109191.Realizable (family ℝ) := by
  rintro ⟨t, h⟩
  let : TopologicalSpace ℝ := t
  let : DiscreteTopology ℝ := discrete_of_family h
  let s : Set ℝ := range (fun n : ℕ => (n : ℝ))
  have hmem : s ∈ family ℝ := (h s).mpr (isOpen_discrete s).isGδ
  rcases hmem with hfinite | hco
  · exact (infinite_range_of_injective (Nat.cast_injective (R := ℝ))) hfinite
  · exact uncountable_complement (countable_range _) hco

end OMA.GDeltaCounter

namespace OMA.GDeltaCounter

open Cardinal Set

theorem small_complement_not_gdelta (t : TopologicalSpace ℝ) (hp : @PolishSpace ℝ t)
    (s : Set ℝ) (hu : ¬ sᶜ.Countable) (hs : Cardinal.mk (↥(sᶜ)) < Cardinal.mk ℝ) :
    ¬ @IsGδ ℝ t s := by
  let : TopologicalSpace ℝ := t
  let : PolishSpace ℝ := hp
  intro hg
  obtain ⟨U, hU, heq⟩ := hg.eq_iInter_nat
  have hcover : sᶜ = ⋃ n, (U n)ᶜ := by rw [heq, compl_iInter]
  have hex : ∃ n, ¬ (U n)ᶜ.Countable := by
    by_contra! hall
    apply hu
    rw [hcover]
    exact countable_iUnion hall
  obtain ⟨n, hn⟩ := hex
  obtain ⟨f, hf, _, hinj⟩ := (hU n).isClosed_compl.exists_nat_bool_injection_of_not_countable hn
  let g : (ℕ → Bool) → ↥(sᶜ) := fun z => ⟨f z, hcover ▸ mem_iUnion_of_mem n (hf ⟨z, rfl⟩)⟩
  have hg_injective : Function.Injective g := fun a b h => hinj (congrArg Subtype.val h)
  have hcard : Cardinal.mk (ℕ → Bool) = Cardinal.mk ℝ := by
    rw [← power_def, mk_bool, mk_nat, two_power_aleph0, mk_real]
  exact hs.not_ge (hcard ▸ mk_le_of_injective hg_injective)

end OMA.GDeltaCounter

namespace OMA.GDeltaCounter

open Set Cardinal

/-- A finite family of sets of size at least an infinite cardinal admits disjoint
copies of that cardinal, one inside each set. Partition by the finite membership
patterns, then split each selected large atom among all of its users. -/
theorem finite_disjoint_embeddings {I K X : Type} [Finite I] [Infinite K]
    (A : I → Set X) (large : ∀ i, #K ≤ #(A i)) :
    ∃ f : I × K ↪ X, ∀ i k, f (i,k) ∈ A i := by
  classical
  let code (x : X) (i : I) : Bool := decide (x ∈ A i)
  let cell (p : I → Bool) : Set X := code ⁻¹' {p}
  have hκ := aleph0_le_mk K
  have hf : #(I → Bool) < (#K).ord.cof :=
    mk_lt_aleph0.trans_le (Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr (isSuccLimit_ord hκ)))
  have hselected (i : I) : ∃ p : I → Bool, #K ≤ #(cell p) ∧ p i = true := by
    obtain ⟨p,t,ht,htsize,hcode⟩ := infinite_pigeonhole_set
      (fun x : A i => code x.val) (#K) (large i) hκ hf
    have hsub : t ⊆ cell p := fun x hx => hcode hx
    obtain ⟨e⟩ := (le_def K t).mp htsize
    let x := e (Classical.arbitrary K)
    have h := congrFun (hcode x.property) i
    refine ⟨p,htsize.trans (mk_le_mk_of_subset hsub),?_⟩
    simpa [code,ht x.property] using h.symm
  choose label big member using hselected
  let Atom := {p : I → Bool // #K ≤ #(cell p)}
  let selected (i : I) : Atom := ⟨label i,big i⟩
  have hprod : #(I × K) ≤ #K := by
    simp only [mk_prod, lift_id]
    exact mul_le_of_le hκ (mk_lt_aleph0.le.trans hκ) le_rfl
  let embed (p : Atom) : I × K ↪ cell p.val :=
    ((le_def _ _).mp (hprod.trans p.property)).some
  let f (v : I × K) : X := (embed (selected v.1) v).val
  have hc (v : I × K) : code (f v) = (selected v.1).val :=
    (embed (selected v.1) v).property
  refine ⟨⟨f,?_⟩,?_⟩
  · intro v w he
    have eq : selected v.1 = selected w.1 := Subtype.ext ((hc v).symm.trans ((congrArg code he).trans (hc w)))
    apply (embed (selected w.1)).injective
    apply Subtype.ext
    change (embed (selected v.1) v).val = (embed (selected w.1) w).val at he
    exact (congrArg (fun p : Atom => ((embed p) v).val) eq).symm.trans he
  · intro i k
    change f (i,k) ∈ A i
    have h := (congrFun (hc (i,k)) i).trans (member i)
    simpa [code] using h

private theorem large_remove_countable {A Q : Set ℝ} (hA : #ℝ ≤ #A) (hQ : Q.Countable) :
    #ℝ ≤ #(A \ Q : Set ℝ) := by
  by_contra! hsmall
  have hlt : #Q < #ℝ := hQ.le_aleph0.trans_lt (mk_real ▸ aleph0_lt_continuum)
  exact ((le_mk_sdiff_add_mk A Q).not_gt ((add_lt_of_lt (aleph0_le_mk ℝ) hsmall hlt).trans_le hA))

def rationalPoints : Set ℝ := range ((↑) : ℚ → ℝ)

/-- In one copy of the real line per exclusion, its inverse image is exactly the
rationals. All remaining points form another copy of the real line. -/
theorem finite_rational_components {I : Type} [Finite I] (S : I → Set ℝ)
    (hS : ∀ i, (S i).Infinite) (hC : ∀ i, #ℝ ≤ #((S i)ᶜ : Set ℝ)) :
    ∃ e : ((I × ℝ) ⊕ ℝ) ≃ ℝ, ∀ i x, e (Sum.inl (i,x)) ∈ S i ↔ x ∈ rationalPoints := by
  classical
  let : Countable rationalPoints := (countable_range ((↑) : ℚ → ℝ)).to_subtype
  let : Infinite rationalPoints :=
    Infinite.of_injective (fun q : ℚ => (⟨(q : ℝ),q,rfl⟩ : rationalPoints))
      (fun q r h => Rat.cast_injective (Subtype.mk.inj h))
  obtain ⟨small,hsmall⟩ := finite_disjoint_embeddings (K := rationalPoints) S (fun i => by
    let := (hS i).to_subtype
    exact mk_le_aleph0.trans (aleph0_le_mk _))
  let used : Set ℝ := range small
  have hused : used.Countable := countable_range _
  let targets : Option I → Set ℝ := fun o => (o.elim univ fun i => (S i)ᶜ) \ used
  have htargets (o : Option I) : #ℝ ≤ #(targets o) := by
    apply large_remove_countable _ hused
    cases o with
    | none => simp
    | some i => exact hC i
  obtain ⟨big,hbig⟩ := finite_disjoint_embeddings (K := ℝ) targets htargets
  have disj (o : Option I) (x : ℝ) : big (o,x) ∉ used := (hbig o x).2
  let piece (v : I × ℝ) : ℝ := if h : v.2 ∈ rationalPoints then small (v.1,⟨v.2,h⟩) else big (some v.1,v.2)
  have hinj : Function.Injective piece := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    by_cases hx : x ∈ rationalPoints <;> by_cases hy : y ∈ rationalPoints
    · simp only [piece, dif_pos hx, dif_pos hy] at h
      obtain ⟨hij,hxy⟩ := Prod.mk.inj (small.injective h)
      exact Prod.ext hij (congrArg Subtype.val hxy)
    · simp only [piece, dif_pos hx, dif_neg hy] at h
      exact (disj (some j) y ⟨_,h⟩).elim
    · simp only [piece, dif_neg hx, dif_pos hy] at h
      exact (disj (some i) x ⟨_,h.symm⟩).elim
    · simp only [piece, dif_neg hx, dif_neg hy] at h
      obtain ⟨hij,hxy⟩ := Prod.mk.inj (big.injective h)
      exact Prod.ext (Option.some.inj hij) hxy
  have reserve (z : ℝ) : big (none,z) ∉ range piece := by
    rintro ⟨⟨i,x⟩,hx⟩
    by_cases h : x ∈ rationalPoints
    · simp only [piece, dif_pos h] at hx
      exact disj none z ⟨_,hx⟩
    · simp only [piece, dif_neg h] at hx
      exact Option.some_ne_none _ (Prod.mk.inj (big.injective hx)).1
  have hrem : #ℝ = #((range piece)ᶜ : Set ℝ) := by
    apply le_antisymm _ (mk_set_le _)
    refine mk_le_of_injective (f := fun z : ℝ => (⟨big (none,z),reserve z⟩ : ((range piece)ᶜ : Set ℝ))) ?_
    exact fun x y h => (Prod.mk.inj (big.injective (congrArg Subtype.val h))).2
  let tail : ℝ ≃ ((range piece)ᶜ : Set ℝ) := (Cardinal.eq.mp hrem).some
  let e := (Equiv.sumCongr (Equiv.ofInjective piece hinj) tail).trans (Equiv.sumCompl (· ∈ range piece))
  refine ⟨e,?_⟩
  intro i x
  change piece (i,x) ∈ S i ↔ x ∈ rationalPoints
  by_cases h : x ∈ rationalPoints
  · simp only [piece, dif_pos h, h, iff_true]
    exact hsmall i ⟨x,h⟩
  · simp only [piece, dif_neg h, h, iff_false]
    exact (hbig (some i) x).1

end OMA.GDeltaCounter

namespace OMA.GDeltaCounter

open Set Cardinal OMA.S_mo_109191

private theorem rationals_not_gdelta : ¬ IsGδ rationalPoints := by
  intro h
  have cover : rationalPoints ⊆ ⋃ q : ℚ, ({(q : ℝ)} : Set ℝ) := by
    rintro x ⟨q,rfl⟩
    exact mem_iUnion.mpr ⟨q,rfl⟩
  have hd := h.dense_iUnion_interior_of_closed Rat.denseRange_cast
    (fun q : ℚ => isClosed_singleton (X := ℝ) (x := (q : ℝ))) cover
  have emptyDense : Dense (∅ : Set ℝ) := by simpa only [interior_singleton, iUnion_empty] using hd
  exact emptyDense.nonempty.ne_empty rfl

private theorem large_polish_avoidance {I : Type} [Finite I] (S : I → Set ℝ)
    (hi : ∀ i, (S i).Infinite) (hc : ∀ i, #ℝ ≤ #((S i)ᶜ : Set ℝ)) :
    ∃ t : TopologicalSpace ℝ, @PolishSpace ℝ t ∧ ∀ i, ¬ @IsGδ ℝ t (S i) := by
  obtain ⟨e,he⟩ := finite_rational_components S hi hc
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  let top : TopologicalSpace ((I × ℝ) ⊕ ℝ) := inferInstance
  refine ⟨TopologicalSpace.induced e.symm top,e.symm.polishSpace_induced,?_⟩
  intro i h
  let g (x : ℝ) := e (Sum.inl (i,x))
  have cg : @Continuous ℝ ℝ _ (TopologicalSpace.induced e.symm top) g := by
    apply continuous_induced_rng.mpr
    simp only [Function.comp_def, g, Equiv.symm_apply_apply]
    exact continuous_inl.comp (continuous_const.prodMk continuous_id)
  have pre : g ⁻¹' S i = rationalPoints := Set.ext fun x => he i x
  have hg := @IsGδ.preimage ℝ ℝ _ (TopologicalSpace.induced e.symm top) g (S i) cg h
  exact rationals_not_gdelta (pre ▸ hg)

/-- Every finite list of nonmembers can be simultaneously excluded from the Gδ
family of one Polish topology on the underlying set of reals. -/
theorem finite_polish_avoidance (E : Finset (Set ℝ)) (he : ∀ s ∈ E, s ∉ family ℝ) :
    ∃ t : TopologicalSpace ℝ, @PolishSpace ℝ t ∧ ∀ s ∈ E, ¬ @IsGδ ℝ t s := by
  classical
  let I := {s : E // #ℝ ≤ #(s.valᶜ : Set ℝ)}
  let S (i : I) : Set ℝ := i.val.val
  obtain ⟨t,ht,avoid⟩ := large_polish_avoidance S
    (fun i h => he _ i.val.property (Or.inl h)) (fun i => i.property)
  refine ⟨t,ht,?_⟩
  intro s hs
  by_cases h : #ℝ ≤ #(sᶜ : Set ℝ)
  · exact avoid ⟨⟨s,hs⟩,h⟩
  · exact small_complement_not_gdelta t ht s (fun hc => he s hs (Or.inr hc)) (lt_of_not_ge h)

private theorem impossible_rules (R : Set (Set ℝ) → Prop)
    (absent : ¬ R (family ℝ))
    (polish : ∀ t : TopologicalSpace ℝ, @PolishSpace ℝ t → R {s | @IsGδ ℝ t s}) :
    ¬ Characterizable R := by
  rintro ⟨rules,hRules⟩
  apply absent
  apply (hRules _).mpr
  intro rule hr premise
  by_contra! no
  obtain ⟨t,hp,avoid⟩ := finite_polish_avoidance rule.conclusions no
  have input : rule.premises ⊆ {s | @IsGδ ℝ t s} := by
    intro s hs
    exact @family_polish ℝ t hp s (premise hs)
  obtain ⟨s,hs,hg⟩ := (hRules _).mp (polish t hp) _ hr input
  exact avoid s hs hg

theorem negative_answers :
    (¬ ∀ X : Type, Characterizable (@Realizable X)) ∧
    (¬ ∀ X : Type, Characterizable (@PolishRealizable X)) := by
  constructor
  · intro h
    exact impossible_rules Realizable not_realizable (fun t _ => ⟨t,fun _ => Iff.rfl⟩) (h ℝ)
  · intro h
    apply impossible_rules (@PolishRealizable ℝ) _ _ (h ℝ)
    · rintro ⟨t,_,ht⟩
      exact not_realizable ⟨t,ht⟩
    · exact fun t ht => ⟨t,ht,fun _ => Iff.rfl⟩

end OMA.GDeltaCounter

theorem OMA.solution : type_of% @OMA.S_mo_109191.main := OMA.GDeltaCounter.negative_answers
