import OMAStatements.S_mo_478154
import Mathlib
open Filter Topology OMA.S_mo_478154
theorem OMA.solution : type_of% @OMA.S_mo_478154.main := by
  intro d F v w hF
  let G := fun (x : ℝ × ℝ) => F (x.1 • (Real.cos x.2 • v + Real.sin x.2 • w))
  have hG : ContDiffAt ℝ 3 G (0,0) := by
    unfold G
    apply ContDiffAt.comp
    · simpa using hF
    · fun_prop
  let u : ℝ × ℝ := (0,1)
  let H := fun x => fderiv ℝ G x u
  have hH : ContDiffAt ℝ 2 H (0,0) := (hG.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  let K := fun x => fderiv ℝ H x u
  have hK : ContDiffAt ℝ 1 K (0,0) := (hH.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have eqD (f : ℝ × ℝ → E d) (t s : ℝ) (hf : DifferentiableAt ℝ f (t,s)) : deriv (fun z => f (t,z)) s = fderiv ℝ f (t,s) u := by
    exact (hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))).deriv
  have eG : ∀ᶠ x in 𝓝 ((0,0) : ℝ × ℝ), deriv (fun z => G (x.1,z)) x.2 = H x := by
    filter_upwards [hG.eventually (by norm_num)] with x hx using eqD G _ _ (hx.differentiableAt (by norm_num))
  have he : (fun t : ℝ => deriv (deriv (fun z => G (t,z))) 0) =ᶠ[𝓝 0] (fun t => K (t,0)) := by
    have hc : Continuous (fun t : ℝ => (t,(0:ℝ))) := by fun_prop
    filter_upwards [hc.continuousAt (x := 0) eG.eventually_nhds, hc.continuousAt (x := 0) (hH.eventually (by norm_num))] with t ht hh
    change ContDiffAt ℝ 2 H (t, 0) at hh
    have hs : Continuous (fun z : ℝ => (t,z)) := by fun_prop
    have h : (deriv (fun z => G (t,z))) =ᶠ[𝓝 0] (fun z => H (t,z)) := hs.continuousAt (x := 0) ht
    exact h.deriv_eq.trans (eqD H _ _ (hh.differentiableAt (by norm_num)))
  have hz := he.eq_of_nhds
  simp [G] at hz
  have hp : DifferentiableAt ℝ (fun t : ℝ => (t,(0:ℝ))) 0 := by fun_prop
  have hd := DifferentiableAt.comp (f := fun t : ℝ => (t,(0:ℝ))) 0 (hK.differentiableAt (by norm_num)) hp
  have hb : (fun t : ℝ => K (t,0)) =O[𝓝 0] (fun t : ℝ => t) := by
    simpa [Function.comp_def, ← hz] using hd.isBigO_sub
  exact hb.congr' he.symm Filter.EventuallyEq.rfl
