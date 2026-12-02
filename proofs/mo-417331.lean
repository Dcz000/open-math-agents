import OMAStatements.S_mo_417331

/-!
# Sobolev regularity of the Fredholm inverse kernel

Write B for the bounded inverse of I + K. The identity B - I = -K + KBK
reduces the problem to the kernel h(x,y) = ⟪k(x,·), B(k(·,y))⟫.
Tensor-product tests recover the weak derivatives of the L²-valued rows
and columns. Their pairings give both weak partial derivatives of h.
-/

/-! Hilbert-space kernel estimates and Fubini identities for the Fredholm inverse problem. -/

open MeasureTheory
open scoped InnerProductSpace

namespace FredholmSandwich

variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma memLp_sections {k : X × Y → ℝ} (hk : MemLp k 2 (μ.prod ν)) :
    (∀ᵐ x ∂μ, MemLp (fun y => k (x,y)) 2 ν) ∧
    (∀ᵐ y ∂ν, MemLp (fun x => k (x,y)) 2 μ) := by
  constructor
  · filter_upwards [hk.1.prodMk_left, hk.integrable_sq.prod_right_ae] with x hm hs
    exact (memLp_two_iff_integrable_sq hm).2 hs
  · filter_upwards [hk.1.prodMk_right, hk.integrable_sq.prod_left_ae] with y hm hs
    exact (memLp_two_iff_integrable_sq hm).2 hs

omit [SFinite μ] [SFinite ν] in
lemma inner_memLp {a : X → H} {b : Y → H} (ha : MemLp a 2 μ) (hb : MemLp b 2 ν) :
    MemLp (fun p : X × Y => ⟪a p.1, b p.2⟫_ℝ) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun p : X × Y => ⟪a p.1, b p.2⟫_ℝ) (μ.prod ν) :=
    ha.1.comp_fst.inner hb.1.comp_snd
  apply (memLp_two_iff_integrable_sq hm).2
  apply (ha.norm.integrable_sq.mul_prod hb.norm.integrable_sq).mono'
    ((continuous_id.pow 2 : Continuous (fun r : ℝ => r ^ 2)).comp_aestronglyMeasurable hm)
  filter_upwards [] with p
  change ‖⟪a p.1, b p.2⟫_ℝ ^ 2‖ ≤ ‖a p.1‖ ^ 2 * ‖b p.2‖ ^ 2
  simpa only [Real.norm_eq_abs, abs_pow, mul_pow] using
    (pow_le_pow_left₀ (abs_nonneg ⟪a p.1, b p.2⟫_ℝ) (abs_real_inner_le_norm _ _) 2)

omit [SFinite μ] [SFinite ν] in
lemma sandwich_memLp {a : X → H} {b : Y → H} (ha : MemLp a 2 μ) (hb : MemLp b 2 ν)
    (B : H →L[ℝ] H) :
    MemLp (fun p : X × Y => ⟪a p.1, B (b p.2)⟫_ℝ) 2 (μ.prod ν) :=
  inner_memLp ha (hb.continuousLinearMap_comp B)

variable [CompleteSpace H]

omit [SFinite ν] in
/-- The sandwich kernel acts on f by applying B to the Bochner integral of the columns. -/
lemma apply_sandwich (u : H) (B : H →L[ℝ] H) {b : Y → H} {f : Y → ℝ}
    (hb : MemLp b 2 ν) (hf : MemLp f 2 ν) :
    (∫ y, ⟪u, B (b y)⟫_ℝ * f y ∂ν) = ⟪u, B (∫ y, f y • b y ∂ν)⟫_ℝ := by
  have h : Integrable (fun y => f y • b y) ν := memLp_one_iff_integrable.mp (hb.smul hf)
  rw [← B.integral_comp_comm h, ← integral_inner (B.integrable_comp h)]
  simp [real_inner_smul_right, mul_comm]

/-- Weak differentiation in y commutes with the sandwich construction.
The two scalar weights specialize to the derivative of a test and the test itself. -/
lemma weak_snd (B : H →L[ℝ] H) {a : X → H} {b db : Y → H} {φ ψ : X × Y → ℝ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 ν) (hdb : MemLp db 2 ν)
    (hφ : MemLp φ 2 (μ.prod ν)) (hψ : MemLp ψ 2 (μ.prod ν))
    (hw : ∀ᵐ x ∂μ, (∫ y, φ (x,y) • b y ∂ν) = -(∫ y, ψ (x,y) • db y ∂ν)) :
    (∫ p, ⟪a p.1, B (b p.2)⟫_ℝ * φ p ∂μ.prod ν) =
      -(∫ p, ⟪a p.1, B (db p.2)⟫_ℝ * ψ p ∂μ.prod ν) := by
  have hL := memLp_one_iff_integrable.mp (hφ.mul' (sandwich_memLp ha hb B) :
    MemLp _ 1 (μ.prod ν))
  have hR := memLp_one_iff_integrable.mp (hψ.mul' (sandwich_memLp ha hdb B) :
    MemLp _ 1 (μ.prod ν))
  rw [integral_prod _ hL, integral_prod _ hR, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hw, (memLp_sections hφ).1, (memLp_sections hψ).1] with x hx hφx hψx
  change (∫ y, ⟪a x, B (b y)⟫_ℝ * φ (x,y) ∂ν) = -(∫ y, ⟪a x, B (db y)⟫_ℝ * ψ (x,y) ∂ν)
  rw [apply_sandwich (a x) B hb hφx, apply_sandwich (a x) B hdb hψx, hx, map_neg, inner_neg_right]

/-- Weak differentiation in x commutes with the same sandwich construction. -/
lemma weak_fst (B : H →L[ℝ] H) {a da : X → H} {b : Y → H} {φ ψ : X × Y → ℝ}
    (ha : MemLp a 2 μ) (hda : MemLp da 2 μ) (hb : MemLp b 2 ν)
    (hφ : MemLp φ 2 (μ.prod ν)) (hψ : MemLp ψ 2 (μ.prod ν))
    (hw : ∀ᵐ y ∂ν, (∫ x, φ (x,y) • a x ∂μ) = -(∫ x, ψ (x,y) • da x ∂μ)) :
    (∫ p, ⟪a p.1, B (b p.2)⟫_ℝ * φ p ∂μ.prod ν) =
      -(∫ p, ⟪da p.1, B (b p.2)⟫_ℝ * ψ p ∂μ.prod ν) := by
  have hL := memLp_one_iff_integrable.mp (hφ.mul' (sandwich_memLp ha hb B) :
    MemLp _ 1 (μ.prod ν))
  have hR := memLp_one_iff_integrable.mp (hψ.mul' (sandwich_memLp hda hb B) :
    MemLp _ 1 (μ.prod ν))
  rw [integral_prod_symm _ hL, integral_prod_symm _ hR, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hw, (memLp_sections hφ).2, (memLp_sections hψ).2] with y hy hφy hψy
  change (∫ x, ⟪a x, B (b y)⟫_ℝ * φ (x,y) ∂μ) = -(∫ x, ⟪da x, B (b y)⟫_ℝ * ψ (x,y) ∂μ)
  simp_rw [real_inner_comm (B (b y)) _]
  have left := apply_sandwich (B (b y)) (ContinuousLinearMap.id ℝ H) ha hφy
  have right := apply_sandwich (B (b y)) (ContinuousLinearMap.id ℝ H) hda hψy
  simp only [ContinuousLinearMap.id_apply] at left right
  rw [left, right, hy, inner_neg_right]

lemma resolvent_remainder {R : Type*} [Ring R] {K B : R}
    (hBK : B * (1 + K) = 1) (hKB : (1 + K) * B = 1) :
    B - 1 = -K + K * B * K := by
  rw [mul_add, mul_one] at hBK
  rw [add_mul, one_mul] at hKB
  have left : K * B = 1 - B := eq_sub_of_add_eq' hKB
  have right : B * K = 1 - B := eq_sub_of_add_eq' hBK
  rw [left, sub_mul, one_mul, right, ← add_sub_assoc, neg_add_cancel, zero_sub, neg_sub]

end FredholmSandwich

/-! Real square-integrable kernels as strongly measurable fields of L² rows. -/

open MeasureTheory MeasureTheory.Measure Set Filter TopologicalSpace
open scoped Topology InnerProductSpace ENNReal

namespace FredholmSandwich

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private lemma measurable_of_dist_point {Z : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] {f : X → Z}
    (hf : ∀ z : Z, Measurable (fun x => dist (f x) z)) : Measurable f := by
  apply measurable_of_isOpen
  intro U hU
  have radii (c : Z) : ∃ r : ℝ, 0 < r ∧ (c ∈ U → Metric.ball c r ⊆ U) := by
    by_cases hc : c ∈ U
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU c hc
      exact ⟨r, hr, fun _ => hsub⟩
    · exact ⟨1, zero_lt_one, fun h => (hc h).elim⟩
  choose r hr hsub using radii
  obtain ⟨s, hsU, hsc, hcover⟩ := countable_cover_nhdsWithin
    (s := U) (f := fun z => Metric.ball z (r z))
    (fun z _ => mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z (hr z)))
  have hEq := Set.Subset.antisymm hcover (Set.iUnion₂_subset fun c hc => hsub c (hsU hc))
  rw [hEq]
  simp only [preimage_iUnion]
  exact MeasurableSet.biUnion hsc fun z _ => measurableSet_lt (hf z) measurable_const

variable {μ : Measure X} {ν : Measure Y} [SFinite ν]

private lemma measurable_row_eLpNorm {g : X × Y → ℝ} (hg : Measurable g) :
    Measurable (fun x => eLpNorm (fun y => g (x,y)) 2 ν) := by
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by simp : (2 : ℝ≥0∞) ≠ ∞)]
  have h : Measurable (fun p : X × Y => ‖g p‖ₑ ^ (2 : ℝ≥0∞).toReal) := by fun_prop
  exact (h.lintegral_prod_right' (ν := ν)).pow_const _

omit [SFinite ν] in
private lemma norm_toLp_sq_integral {u : Y → ℝ} (hu : MemLp u 2 ν) :
    ‖hu.toLp u‖ ^ 2 = ∫ y, u y ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with y hy
  simp [hy, sq]

variable [SFinite μ]

/-- Choose row representatives in L² jointly in the first variable, for an arbitrary
square-integrable real kernel (including representatives measurable only almost everywhere). -/
lemma exists_memLp_rows [SecondCountableTopology (Lp ℝ 2 ν)] {k : X × Y → ℝ}
    (hk : MemLp k 2 (μ.prod ν)) :
    ∃ rows : X → Lp ℝ 2 ν, MemLp rows 2 μ ∧
      ∀ᵐ x ∂μ, (fun y => rows x y) =ᵐ[ν] (fun y => k (x,y)) := by
  classical
  let g := hk.1.mk k
  have hmeas : Measurable g := hk.1.stronglyMeasurable_mk.measurable
  have heq : k =ᵐ[μ.prod ν] g := hk.1.ae_eq_mk
  have hg : MemLp g 2 (μ.prod ν) := (memLp_congr_ae heq).mp hk
  let good := {x : X | eLpNorm (fun y => g (x,y)) 2 ν < ∞}
  have good_meas : MeasurableSet good := measurableSet_lt (measurable_row_eLpNorm hmeas) measurable_const
  have slice (x : X) (hx : x ∈ good) : MemLp (fun y => g (x,y)) 2 ν :=
    ⟨(hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, hx⟩
  let rows (x : X) : Lp ℝ 2 ν :=
    if hx : x ∈ good then (slice x hx).toLp (fun y => g (x,y)) else 0
  have rep {x} (hx : x ∈ good) : (fun y => rows x y) =ᵐ[ν] (fun y => g (x,y)) := by
    simpa only [rows, dif_pos hx] using (slice x hx).coeFn_toLp
  have hgood : ∀ᵐ x ∂μ, x ∈ good := (memLp_sections hg).1.mono fun _ h => h.2
  let : MeasurableSpace (Lp ℝ 2 ν) := borel _
  have : BorelSpace (Lp ℝ 2 ν) := ⟨rfl⟩
  have hrows : Measurable rows := by
    apply measurable_of_dist_point
    intro c
    let D (x : X) := (eLpNorm (fun y => g (x,y) - c y) 2 ν).toReal
    have hD : Measurable D := (measurable_row_eLpNorm
      (hmeas.sub ((Lp.stronglyMeasurable c).measurable.comp measurable_snd))).ennreal_toReal
    convert Measurable.piecewise good_meas hD (measurable_const (a := dist 0 c)) using 1
    ext x
    by_cases hx : x ∈ good
    · rw [piecewise_eq_of_mem good _ _ hx, Lp.dist_def]
      apply congrArg ENNReal.toReal
      exact eLpNorm_congr_ae ((rep hx).sub Filter.EventuallyEq.rfl)
    · simp only [rows, dif_neg hx, piecewise_eq_of_notMem good _ _ hx]
  refine ⟨rows, (memLp_two_iff_integrable_sq_norm hrows.aestronglyMeasurable).2 ?_, ?_⟩
  · apply hg.integrable_sq.integral_prod_left.congr
    filter_upwards [hgood] with x hx
    simpa only [rows, dif_pos hx] using (norm_toLp_sq_integral (slice x hx)).symm
  · filter_upwards [hgood, ae_ae_of_ae_prod heq] with x hx hkg
    have hkg' : (fun y => k (x,y)) =ᵐ[ν] (fun y => g (x,y)) := hkg
    exact (rep hx).trans hkg'.symm

/-- A jointly square-integrable real kernel gives a bounded linear map on quotient L² spaces,
with the desired integral representation on almost every row for each argument. -/
lemma exists_kernelOperator [SecondCountableTopology (Lp ℝ 2 ν)] {k : X × Y → ℝ}
    (hk : MemLp k 2 (μ.prod ν)) :
    ∃ K : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ, ∀ f : Lp ℝ 2 ν,
      (fun x => K f x) =ᵐ[μ] (fun x => ∫ y, k (x,y) * f y ∂ν) := by
  obtain ⟨a, ha, hrep⟩ := exists_memLp_rows hk
  let pair : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν →L[ℝ] ℝ := innerSL ℝ
  let K := (pair.compLpL₂ 2 μ).flip (ha.toLp a)
  refine ⟨K, fun f => ?_⟩
  filter_upwards [(pair f).coeFn_compLp (ha.toLp a), ha.coeFn_toLp, hrep] with x hK hx hrow
  change (pair f).compLp (ha.toLp a) x = _
  rw [hK, hx]
  change ⟪f, a x⟫_ℝ = _
  rw [L2.inner_def]
  exact integral_congr_ae (hrow.mono fun y hy => by simp [hy])

omit [SFinite μ] [SFinite ν] in
/-- The hypothesis about representatives appearing in the Fredholm question yields a
bounded two-sided inverse for the bundled operator on the L² quotient. -/
lemma inverse_from_representatives {k : X × X → ℝ}
    (K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hK : ∀ f : Lp ℝ 2 μ, (fun x => K f x) =ᵐ[μ] (fun x => ∫ y, k (x,y) * f y ∂μ))
    (solve : ∀ f : X → ℝ, MemLp f 2 μ → ∃ u : X → ℝ, MemLp u 2 μ ∧
      (fun x => u x + ∫ y, k (x,y) * u y ∂μ) =ᵐ[μ] f ∧
      ∀ v : X → ℝ, MemLp v 2 μ →
        (fun x => v x + ∫ y, k (x,y) * v y ∂μ) =ᵐ[μ] f → v =ᵐ[μ] u) :
    ∃ B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, B * (1 + K) = 1 ∧ (1 + K) * B = 1 := by
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := 1 + K
  have rep (u : Lp ℝ 2 μ) :
      (fun x => T u x) =ᵐ[μ] (fun x => u x + ∫ y, k (x,y) * u y ∂μ) :=
    (Lp.coeFn_add u (K u)).trans (Filter.EventuallyEq.rfl.add (hK u))
  have hinj : Function.Injective T := by
    intro u v huv
    obtain ⟨w, _, _, uniq⟩ := solve (T u) (Lp.memLp (T u))
    have hu := uniq u (Lp.memLp u) (rep u).symm
    have hv := uniq v (Lp.memLp v) (by rw [huv]; exact (rep v).symm)
    exact Lp.ext (hu.trans hv.symm)
  have hsurj : Function.Surjective T := by
    intro f
    obtain ⟨u, hu, hs, _⟩ := solve f (Lp.memLp f)
    refine ⟨hu.toLp u, Lp.ext ?_⟩
    filter_upwards [rep (hu.toLp u), hu.coeFn_toLp, hs] with x hx hx' hf
    have hrow : (∫ y, k (x,y) * hu.toLp u y ∂μ) = ∫ y, k (x,y) * u y ∂μ :=
      integral_congr_ae (hu.coeFn_toLp.mono fun y hy => congrArg (k (x,y) * ·) hy)
    simpa only [hx, hx', hrow] using hf
  let e := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨e.symm.toContinuousLinearMap, ?_, ?_⟩
  · ext1 u
    exact e.symm_apply_apply u
  · ext1 f
    exact e.apply_symm_apply f

/-- Column synthesis gives precisely the same operator as row evaluation. -/
lemma apply_eq_column_integral {k : X × Y → ℝ} (hk : MemLp k 2 (μ.prod ν))
    {b : Y → Lp ℝ 2 μ} (hb : MemLp b 2 ν)
    (hcol : ∀ᵐ y ∂ν, (fun x => b y x) =ᵐ[μ] (fun x => k (x,y)))
    (K : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ)
    (hK : ∀ f : Lp ℝ 2 ν, (fun x => K f x) =ᵐ[μ] (fun x => ∫ y, k (x,y) * f y ∂ν))
    (f : Lp ℝ 2 ν) : K f = ∫ y, f y • b y ∂ν := by
  apply ext_inner_left ℝ
  intro g
  have hgf : MemLp (fun p : X × Y => g p.1 * f p.2) 2 (μ.prod ν) := by
    simpa only [Real.inner_apply, mul_comm] using inner_memLp (Lp.memLp g) (Lp.memLp f)
  let t (p : X × Y) := k p * (g p.1 * f p.2)
  have ht : Integrable t (μ.prod ν) := memLp_one_iff_integrable.mp (hgf.mul' hk)
  have hfb : Integrable (fun y => f y • b y) ν := memLp_one_iff_integrable.mp (hb.smul (Lp.memLp f))
  rw [← integral_inner hfb g, L2.inner_def]
  calc
    _ = ∫ x, ∫ y, t (x,y) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hK f] with x hx
      change K f x * g x = _
      rw [hx, ← integral_mul_const]
      apply integral_congr_ae
      exact .of_forall fun y => by dsimp [t]; ring
    _ = ∫ y, ∫ x, t (x,y) ∂μ ∂ν := (integral_prod t ht).symm.trans (integral_prod_symm t ht)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hcol] with y hy
      change _ = ⟪g, f y • b y⟫_ℝ
      rw [real_inner_smul_right, L2.inner_def, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hy] with x hx
      change k (x,y) * (g x * f y) = f y * (b y x * g x)
      rw [hx]
      ring

end FredholmSandwich

/-! Passing from scalar tensor-product tests to weak identities for rows in L². -/

open MeasureTheory MeasureTheory.Measure Set Filter TopologicalSpace
open scoped Topology InnerProductSpace ContDiff ENNReal

namespace FredholmSandwich

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

lemma row_pairing {k : X × Y → ℝ} (hk : MemLp k 2 (μ.prod ν))
    {a : X → Lp ℝ 2 ν} (ha : MemLp a 2 μ)
    (hrep : ∀ᵐ x ∂μ, (fun y => a x y) =ᵐ[ν] (fun y => k (x,y)))
    {w : X → ℝ} {g : Y → ℝ} (hw : MemLp w 2 μ) (hg : MemLp g 2 ν) :
    (∫ p, k p * (w p.1 * g p.2) ∂μ.prod ν) = ⟪hg.toLp g, ∫ x, w x • a x ∂μ⟫_ℝ := by
  have hwg : MemLp (fun p : X × Y => w p.1 * g p.2) 2 (μ.prod ν) := by
    simpa only [Real.inner_apply, mul_comm] using inner_memLp hw hg
  have ht : Integrable (fun p : X × Y => k p * (w p.1 * g p.2)) (μ.prod ν) :=
    memLp_one_iff_integrable.mp (hwg.mul' hk)
  have hwa : Integrable (fun x => w x • a x) μ := memLp_one_iff_integrable.mp (ha.smul hw)
  rw [integral_prod _ ht, ← integral_inner hwa]
  apply integral_congr_ae
  filter_upwards [hrep] with x hx
  change _ = ⟪hg.toLp g, w x • a x⟫_ℝ
  rw [real_inner_smul_right, L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hx,hg.coeFn_toLp] with y hy hy'
  change k (x,y) * (w x * g y) = w x * (a x y * hg.toLp g y)
  rw [hy,hy']
  ring

section RealInterval

variable {m : Measure ℝ} [IsFiniteMeasure m] {U : Set ℝ}

/-- Smooth functions supported inside an open set of full m-measure separate L² vectors. -/
lemma zero_of_smooth_tests (hU : IsOpen U) (hfull : ∀ᵐ x ∂m, x ∈ U) (v : Lp ℝ 2 m)
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      (∫ x, g x * v x ∂m) = 0) : v = 0 := by
  have hloc := ((Lp.memLp v).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).locallyIntegrable
  have he := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hloc.locallyIntegrableOn U) (fun g hdiff hcs hsu => h g hdiff hcs hsu)
  apply Lp.ext
  filter_upwards [he,hfull,Lp.coeFn_zero ℝ 2 m] with x hx hmem h0
  exact (hx hmem).trans h0.symm

lemma weak_rows_of_tensor_tests {k dk : X × ℝ → ℝ}
    (hk : MemLp k 2 (μ.prod m)) (hdk : MemLp dk 2 (μ.prod m))
    {a da : X → Lp ℝ 2 m} (ha : MemLp a 2 μ) (hda : MemLp da 2 μ)
    (hrep : ∀ᵐ x ∂μ, (fun y => a x y) =ᵐ[m] (fun y => k (x,y)))
    (hdrep : ∀ᵐ x ∂μ, (fun y => da x y) =ᵐ[m] (fun y => dk (x,y)))
    {w dw : X → ℝ} (hw : MemLp w 2 μ) (hdw : MemLp dw 2 μ)
    (hU : IsOpen U) (hfull : ∀ᵐ x ∂m, x ∈ U)
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      (∫ p, k p * (dw p.1 * g p.2) ∂μ.prod m) =
        -(∫ p, dk p * (w p.1 * g p.2) ∂μ.prod m)) :
    (∫ x, dw x • a x ∂μ) = -(∫ x, w x • da x ∂μ) := by
  apply eq_neg_of_add_eq_zero_left
  apply zero_of_smooth_tests hU hfull
  intro g hdiff hcs hsu
  have hg : MemLp g 2 m := hdiff.continuous.memLp_of_hasCompactSupport hcs
  have he := h g hdiff hcs hsu
  rw [row_pairing hk ha hrep hdw hg, row_pairing hdk hda hdrep hw hg] at he
  let v := (∫ x, dw x • a x ∂μ) + ∫ x, w x • da x ∂μ
  have hz : ⟪hg.toLp g, v⟫_ℝ = 0 := by
    rw [show v = _ from rfl, inner_add_right, he, neg_add_cancel]
  rw [L2.inner_def] at hz
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards [hg.coeFn_toLp] with x hx
  change g x * v x = v x * hg.toLp g x
  rw [hx,mul_comm]

end RealInterval
end FredholmSandwich

/-! Tensor and slice tests for both first weak derivatives on an open square. -/

open MeasureTheory MeasureTheory.Measure Set Filter TopologicalSpace
open scoped Topology ContDiff ENNReal

namespace FredholmSandwich

def box (O : Opens ℝ) : Opens (ℝ × ℝ) := ⟨(O : Set ℝ) ×ˢ O, O.isOpen.prod O.isOpen⟩

private lemma tsupport_tensor (f g : ℝ → ℝ) :
    tsupport (fun p : ℝ × ℝ => f p.1 * g p.2) = tsupport f ×ˢ tsupport g := by
  have he : Function.support (fun p : ℝ × ℝ => f p.1 * g p.2) =
      Function.support f ×ˢ Function.support g := by
    ext p
    simp [Function.mem_support]
  rw [tsupport, he, closure_prod_eq]
  rfl

noncomputable def tensorTest {O : Opens ℝ} (f g : TestFunction O ℝ ⊤) : TestFunction (box O) ℝ ⊤ where
  toFun p := f p.1 * g p.2
  contDiff' := (f.contDiff.comp contDiff_fst).mul (g.contDiff.comp contDiff_snd)
  hasCompactSupport' := by
    change IsCompact (tsupport (fun p : ℝ × ℝ => f p.1 * g p.2))
    rw [tsupport_tensor]; exact f.hasCompactSupport.prod g.hasCompactSupport
  tsupport_subset' := by
    rw [tsupport_tensor]; exact Set.prod_mono f.tsupport_subset g.tsupport_subset

noncomputable def sliceX {O : Opens ℝ} (ψ : TestFunction (box O) ℝ ⊤) (y : ℝ) : TestFunction O ℝ ⊤ :=
  let K := Prod.fst '' tsupport (fun p => ψ p)
  have hK : IsCompact K := ψ.hasCompactSupport.image continuous_fst
  have hs : tsupport (fun x => ψ (x,y)) ⊆ K := closure_minimal
    (fun x hx => ⟨(x,y), subset_tsupport _ hx, rfl⟩) hK.isClosed
  ⟨fun x => ψ (x,y), ψ.contDiff.comp (contDiff_id.prodMk contDiff_const),
    hK.of_isClosed_subset (isClosed_tsupport _) hs,
    fun x hx => by obtain ⟨p,hp,rfl⟩ := hs hx; exact (ψ.tsupport_subset hp).1⟩

noncomputable def sliceY {O : Opens ℝ} (ψ : TestFunction (box O) ℝ ⊤) (x : ℝ) : TestFunction O ℝ ⊤ :=
  let K := Prod.snd '' tsupport (fun p => ψ p)
  have hK : IsCompact K := ψ.hasCompactSupport.image continuous_snd
  have hs : tsupport (fun y => ψ (x,y)) ⊆ K := closure_minimal
    (fun y hy => ⟨(x,y), subset_tsupport _ hy, rfl⟩) hK.isClosed
  ⟨fun y => ψ (x,y), ψ.contDiff.comp (contDiff_const.prodMk contDiff_id),
    hK.of_isClosed_subset (isClosed_tsupport _) hs,
    fun y hy => by obtain ⟨p,hp,rfl⟩ := hs hy; exact (ψ.tsupport_subset hp).2⟩

lemma deriv_sliceX {O : Opens ℝ} (ψ : TestFunction (box O) ℝ ⊤) (x y : ℝ) :
    deriv (fun z => ψ (z,y)) x = (fderiv ℝ (fun p => ψ p) (x,y)) (1,0) := by
  have h := ((ψ.contDiff.differentiable (by simp)) (x,y)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
  exact h.hasDerivAt.deriv

lemma deriv_sliceY {O : Opens ℝ} (ψ : TestFunction (box O) ℝ ⊤) (x y : ℝ) :
    deriv (fun z => ψ (x,z)) y = (fderiv ℝ (fun p => ψ p) (x,y)) (0,1) := by
  have h := ((ψ.contDiff.differentiable (by simp)) (x,y)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
  exact h.hasDerivAt.deriv

lemma fderiv_tensor_x {O : Opens ℝ} (f g : TestFunction O ℝ ⊤) (x y : ℝ) :
    (fderiv ℝ (fun p => tensorTest f g p) (x,y)) (1,0) = deriv f x * g y := by
  rw [← deriv_sliceX]
  exact ((f.contDiff.differentiable (by simp) x).hasDerivAt.mul_const (g y)).deriv

lemma fderiv_tensor_y {O : Opens ℝ} (f g : TestFunction O ℝ ⊤) (x y : ℝ) :
    (fderiv ℝ (fun p => tensorTest f g p) (x,y)) (0,1) = f x * deriv g y := by
  rw [← deriv_sliceY]
  exact ((g.contDiff.differentiable (by simp) y).hasDerivAt.const_mul (f x)).deriv

variable {m : Measure ℝ} [IsFiniteMeasure m] {O : Opens ℝ}

lemma weak_row_test {k dk : ℝ × ℝ → ℝ}
    (hk : MemLp k 2 (m.prod m)) (hdk : MemLp dk 2 (m.prod m))
    {a da : ℝ → Lp ℝ 2 m} (ha : MemLp a 2 m) (hda : MemLp da 2 m)
    (hrep : ∀ᵐ x ∂m, (fun y => a x y) =ᵐ[m] (fun y => k (x,y)))
    (hdrep : ∀ᵐ x ∂m, (fun y => da x y) =ᵐ[m] (fun y => dk (x,y)))
    (hfull : ∀ᵐ x ∂m, x ∈ O)
    (hw : ∀ T : TestFunction (box O) ℝ ⊤,
      (∫ p, k p * (fderiv ℝ (fun z => T z) p) (1,0) ∂m.prod m) =
        -(∫ p, dk p * T p ∂m.prod m)) (ψ : TestFunction (box O) ℝ ⊤) (y : ℝ) :
    (∫ x, (fderiv ℝ (fun z => ψ z) (x,y)) (1,0) • a x ∂m) =
      -(∫ x, ψ (x,y) • da x ∂m) := by
  let η := sliceX ψ y
  have hη : MemLp (fun x => η x) 2 m := η.contDiff.continuous.memLp_of_hasCompactSupport η.hasCompactSupport
  have hdη : MemLp (deriv η) 2 m :=
    (η.contDiff.continuous_deriv (by simp)).memLp_of_hasCompactSupport η.hasCompactSupport.deriv
  have key := weak_rows_of_tensor_tests hk hdk ha hda hrep hdrep hη hdη O.isOpen hfull
  suffices e : (∫ x, deriv η x • a x ∂m) = -(∫ x, η x • da x ∂m) by
    change (∫ x, deriv (fun z => ψ (z,y)) x • a x ∂m) = -(∫ x, ψ (x,y) • da x ∂m) at e
    simpa only [deriv_sliceX] using e
  apply key
  intro g hg hcs hsub
  let γ : TestFunction O ℝ ⊤ := ⟨g,hg,hcs,hsub⟩
  have e := hw (tensorTest η γ)
  have hpart (p : ℝ × ℝ) : (fderiv ℝ (fun z => tensorTest η γ z) p) (1,0) =
      deriv η p.1 * g p.2 := fderiv_tensor_x η γ p.1 p.2
  have hval (p : ℝ × ℝ) : tensorTest η γ p = η p.1 * g p.2 := rfl
  simp_rw [hpart] at e
  simpa only [hval] using e

private lemma swap_product_test (k : ℝ × ℝ → ℝ) (u v : ℝ → ℝ) :
    (∫ p : ℝ × ℝ, k p.swap * (u p.1 * v p.2) ∂m.prod m) =
      ∫ p, k p * (v p.1 * u p.2) ∂m.prod m := by
  calc
    _ = ∫ p, k p.swap * (v p.swap.1 * u p.swap.2) ∂m.prod m :=
      integral_congr_ae <| .of_forall fun ⟨x,y⟩ => by
        change k (y,x) * (u x * v y) = k (y,x) * (v y * u x)
        rw [mul_comm (u x)]
    _ = _ := integral_prod_swap (μ := m) (ν := m) (fun p => k p * (v p.1 * u p.2))

lemma weak_column_test {k dk : ℝ × ℝ → ℝ}
    (hk : MemLp k 2 (m.prod m)) (hdk : MemLp dk 2 (m.prod m))
    {b db : ℝ → Lp ℝ 2 m} (hb : MemLp b 2 m) (hdb : MemLp db 2 m)
    (hrep : ∀ᵐ y ∂m, (fun x => b y x) =ᵐ[m] (fun x => k (x,y)))
    (hdrep : ∀ᵐ y ∂m, (fun x => db y x) =ᵐ[m] (fun x => dk (x,y)))
    (hfull : ∀ᵐ x ∂m, x ∈ O)
    (hw : ∀ T : TestFunction (box O) ℝ ⊤,
      (∫ p, k p * (fderiv ℝ (fun z => T z) p) (0,1) ∂m.prod m) =
        -(∫ p, dk p * T p ∂m.prod m)) (ψ : TestFunction (box O) ℝ ⊤) (x : ℝ) :
    (∫ y, (fderiv ℝ (fun z => ψ z) (x,y)) (0,1) • b y ∂m) =
      -(∫ y, ψ (x,y) • db y ∂m) := by
  let η := sliceY ψ x
  have hη : MemLp (fun y => η y) 2 m := η.contDiff.continuous.memLp_of_hasCompactSupport η.hasCompactSupport
  have hdη : MemLp (deriv η) 2 m :=
    (η.contDiff.continuous_deriv (by simp)).memLp_of_hasCompactSupport η.hasCompactSupport.deriv
  have key := weak_rows_of_tensor_tests (hk.comp_measurePreserving (measurePreserving_swap (μ := m) (ν := m)))
    (hdk.comp_measurePreserving (measurePreserving_swap (μ := m) (ν := m))) hb hdb hrep hdrep
    hη hdη O.isOpen hfull
  suffices e : (∫ y, deriv η y • b y ∂m) = -(∫ y, η y • db y ∂m) by
    change (∫ y, deriv (fun z => ψ (x,z)) y • b y ∂m) = -(∫ y, ψ (x,y) • db y ∂m) at e
    simpa only [deriv_sliceY] using e
  apply key
  intro g hg hcs hsub
  let γ : TestFunction O ℝ ⊤ := ⟨g,hg,hcs,hsub⟩
  change (∫ p, k p.swap * (deriv η p.1 * g p.2) ∂m.prod m) =
    -(∫ p, dk p.swap * (η p.1 * g p.2) ∂m.prod m)
  rw [swap_product_test, swap_product_test]
  have e := hw (tensorTest γ η)
  have hpart (p : ℝ × ℝ) : (fderiv ℝ (fun z => tensorTest γ η z) p) (0,1) =
      g p.1 * deriv η p.2 := fderiv_tensor_y γ η p.1 p.2
  have hval (p : ℝ × ℝ) : tensorTest γ η p = g p.1 * η p.2 := rfl
  simp_rw [hpart] at e
  simpa only [hval] using e

end FredholmSandwich

open MeasureTheory Filter TopologicalSpace
open scoped Topology

namespace FredholmSandwich

lemma weak_sub {X : Type*} [MeasurableSpace X] {m : Measure X}
    {k h dk dh φ ψ : X → ℝ}
    (hk : MemLp k 2 m) (hh : MemLp h 2 m) (hdk : MemLp dk 2 m) (hdh : MemLp dh 2 m)
    (hφ : MemLp φ 2 m) (hψ : MemLp ψ 2 m)
    (ek : (∫ x, k x * φ x ∂m) = -(∫ x, dk x * ψ x ∂m))
    (eh : (∫ x, h x * φ x ∂m) = -(∫ x, dh x * ψ x ∂m)) :
    (∫ x, (h x - k x) * φ x ∂m) = -(∫ x, (dh x - dk x) * ψ x ∂m) := by
  simp_rw [sub_mul]
  rw [integral_sub (memLp_one_iff_integrable.mp (hφ.mul' hh))
      (memLp_one_iff_integrable.mp (hφ.mul' hk)),
    integral_sub (memLp_one_iff_integrable.mp (hψ.mul' hdh))
      (memLp_one_iff_integrable.mp (hψ.mul' hdk)),ek,eh]
  abel

lemma test_partial_memLp {O : Opens (ℝ × ℝ)} (ψ : TestFunction O ℝ ⊤)
    (v : ℝ × ℝ) {m : Measure (ℝ × ℝ)} [IsFiniteMeasure m] :
    MemLp (fun p => fderiv ℝ (fun z => ψ z) p v) 2 m :=
  ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (ψ.hasCompactSupport.fderiv_apply ℝ v)

end FredholmSandwich

/-! An a.e. formula for solutions of the Fredholm equation on representatives. -/

open MeasureTheory Filter
open scoped InnerProductSpace

namespace FredholmSandwich

variable {X : Type*} [MeasurableSpace X] {m : Measure X} [SFinite m]

lemma solves_with_sandwich {k : X × X → ℝ} (hk : MemLp k 2 (m.prod m))
    {a b : X → Lp ℝ 2 m} (ha : MemLp a 2 m) (hb : MemLp b 2 m)
    (hrow : ∀ᵐ x ∂m, (fun y => a x y) =ᵐ[m] (fun y => k (x,y)))
    (hcol : ∀ᵐ y ∂m, (fun x => b y x) =ᵐ[m] (fun x => k (x,y)))
    (K B : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m)
    (hK : ∀ g : Lp ℝ 2 m, (fun x => K g x) =ᵐ[m] (fun x => ∫ y, k (x,y) * g y ∂m))
    (hBK : B * (1 + K) = 1) (hKB : (1 + K) * B = 1)
    (f u : X → ℝ) (hf : MemLp f 2 m) (hu : MemLp u 2 m)
    (hs : (fun x => u x + ∫ y, k (x,y) * u y ∂m) =ᵐ[m] f) :
    u =ᵐ[m] (fun x => f x + ∫ y, (⟪a x, B (b y)⟫_ℝ - k (x,y)) * f y ∂m) := by
  let F := hf.toLp f
  let U := hu.toLp u
  have hU : (1 + K) U = F := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add U (K U), hK U, hu.coeFn_toLp, hf.coeFn_toLp, hs]
      with x hsum hKu hux hfx hsx
    have he : (∫ y, k (x,y) * U y ∂m) = ∫ y, k (x,y) * u y ∂m :=
      integral_congr_ae (hu.coeFn_toLp.mono fun y hy => congrArg (k (x,y) * ·) hy)
    change (U + K U) x = F x
    calc
      _ = U x + K U x := hsum
      _ = f x := by simpa only [show U x = u x from hux, hKu, he] using hsx
      _ = _ := hfx.symm
  have hBU : B F = U := by
    rw [← hU]
    exact DFunLike.congr_fun hBK U
  have hformula : U = F + (K (B (K F)) - K F) := by
    have e := DFunLike.congr_fun (resolvent_remainder hBK hKB) F
    change B F - F = -(K F) + K (B (K F)) at e
    rw [hBU] at e
    calc
      U = (U - F) + F := (sub_add_cancel U F).symm
      _ = _ := by rw [e]; abel
  have hcolF : K F = ∫ y, f y • b y ∂m :=
    (apply_eq_column_integral hk hb hcol K hK F).trans
      (integral_congr_ae (hf.coeFn_toLp.mono fun y hy => congrArg (· • b y) hy))
  have hleft : (fun x => K (B (K F)) x) =ᵐ[m] fun x => ∫ y, ⟪a x, B (b y)⟫_ℝ * f y ∂m := by
    filter_upwards [hK (B (K F)),hrow] with x hx hax
    rw [hx, apply_sandwich (a x) B hb hf, ← hcolF, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hax] with y hy
    simp [hy, mul_comm]
  have hright : (fun x => K F x) =ᵐ[m] fun x => ∫ y, k (x,y) * f y ∂m := by
    filter_upwards [hK F] with x hx
    exact hx.trans (integral_congr_ae (hf.coeFn_toLp.mono fun y hy => congrArg (k (x,y) * ·) hy))
  have hsum := Lp.coeFn_add F (K (B (K F)) - K F)
  rw [← hformula] at hsum
  filter_upwards [hu.coeFn_toLp,hf.coeFn_toLp,hsum,Lp.coeFn_sub (K (B (K F))) (K F),
    hleft,hright,(memLp_sections hk).1,(memLp_sections (sandwich_memLp ha hb B)).1]
    with x hux hfx hsumx hsubx hL hR hkx hhx
  have he : (∫ y, (⟪a x, B (b y)⟫_ℝ - k (x,y)) * f y ∂m) =
      (∫ y, ⟪a x, B (b y)⟫_ℝ * f y ∂m) - ∫ y, k (x,y) * f y ∂m := by
    simp_rw [sub_mul]
    exact integral_sub (memLp_one_iff_integrable.mp (hf.mul' hhx))
      (memLp_one_iff_integrable.mp (hf.mul' hkx))
  change U x = F x + (K (B (K F)) - K F) x at hsumx
  change F x = f x at hfx
  change U x = u x at hux
  change (K (B (K F)) - K F) x = K (B (K F)) x - K F x at hsubx
  rw [he, ← hux, hsumx, hfx, hsubx, hL, hR]

end FredholmSandwich

open MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped Topology InnerProductSpace ENNReal
open OMA.S_mo_417331 FredholmSandwich

theorem OMA.solution : type_of% @OMA.S_mo_417331.main := by
  intro k hk hsolve
  let O : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
  let m := intervalVolume
  have : IsFiniteMeasure m := ⟨by
    change volume.restrict (Icc (0 : ℝ) 1) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have hfull : ∀ᵐ x ∂m, x ∈ O := by
    change ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), x ∈ Ioo 0 1
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  obtain ⟨hk, dx, dy, hdx, hdy, htest⟩ := hk
  change MemLp k 2 (m.prod m) at hk
  change MemLp dx 2 (m.prod m) at hdx
  change MemLp dy 2 (m.prod m) at hdy
  obtain ⟨a, ha, hrow⟩ := exists_memLp_rows hk
  obtain ⟨da, hda, hdrow⟩ := exists_memLp_rows hdx
  obtain ⟨b, hb, hcol⟩ := exists_memLp_rows (hk.comp_measurePreserving (measurePreserving_swap (μ := m) (ν := m)))
  obtain ⟨db, hdb, hdcol⟩ := exists_memLp_rows (hdy.comp_measurePreserving (measurePreserving_swap (μ := m) (ν := m)))
  obtain ⟨K, hK⟩ := exists_kernelOperator hk
  obtain ⟨B, hBK, hKB⟩ := inverse_from_representatives K hK hsolve
  let h (p : ℝ × ℝ) := ⟪a p.1, B (b p.2)⟫_ℝ
  let hx (p : ℝ × ℝ) := ⟪da p.1, B (b p.2)⟫_ℝ
  let hy (p : ℝ × ℝ) := ⟪a p.1, B (db p.2)⟫_ℝ
  have hh : MemLp h 2 (m.prod m) := sandwich_memLp ha hb B
  have hhx : MemLp hx 2 (m.prod m) := sandwich_memLp hda hb B
  have hhy : MemLp hy 2 (m.prod m) := sandwich_memLp ha hdb B
  refine ⟨fun p => h p - k p, ?_, solves_with_sandwich hk ha hb hrow hcol K B hK hBK hKB⟩
  refine ⟨hh.sub hk, fun p => hx p - dx p, fun p => hy p - dy p, hhx.sub hdx, hhy.sub hdy, ?_⟩
  intro ψ
  have hψ : MemLp (fun p => ψ p) 2 (m.prod m) :=
    ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  constructor
  · have hφ := test_partial_memLp (m := m.prod m) ψ (1,0)
    apply weak_sub hk hh hdx hhx hφ hψ (htest ψ).1
    apply weak_fst B ha hda hb hφ hψ
    exact Filter.Eventually.of_forall <| weak_row_test (O := O) hk hdx ha hda hrow hdrow hfull
      (fun T => (htest T).1) ψ
  · have hφ := test_partial_memLp (m := m.prod m) ψ (0,1)
    apply weak_sub hk hh hdy hhy hφ hψ (htest ψ).2
    apply weak_snd B ha hb hdb hφ hψ
    exact Filter.Eventually.of_forall <| weak_column_test (O := O) hk hdy hb hdb hcol hdcol hfull
      (fun T => (htest T).2) ψ
