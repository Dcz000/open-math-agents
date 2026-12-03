import OMAStatements.S_mo_260961
import Mathlib
open scoped Manifold ContDiff
open OMA.S_mo_260961
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
private lemma coordEq (F : Diffeomorph 𝓘(ℝ,E n) 𝓘(ℝ,E n) M M ∞) (g : Tensor n M) (s : E n → M) (hs : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E n) ∞ s) : coeff (pb F g) s = coeff g (F ∘ s) := by
  funext y i j
  have hd := F.contMDiff.mdifferentiable (by decide)
  simp [coeff, pb, mfderiv_comp y (hd _) (hs.mdifferentiable (by decide) _)]
  rfl
private lemma regularComp (F : Diffeomorph 𝓘(ℝ,E n) 𝓘(ℝ,E n) M M ∞) (s : E n → M) (hs : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E n) ∞ s) (x : E n) (hx : Function.Bijective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E n) s x)) : Function.Bijective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E n) (F ∘ s) x) := by
  rw [mfderiv_comp x (F.contMDiff.mdifferentiable (by decide) _) (hs.mdifferentiable (by decide) _)]
  apply Function.Bijective.comp _ hx
  let p := s x
  let L : E n →L[ℝ] E n := mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E n) F p
  change Function.Bijective L
  suffices h : Function.Injective L from ⟨h, (show Function.Injective L.toLinearMap ↔ Function.Surjective L.toLinearMap from LinearMap.injective_iff_surjective).mp h⟩
  have hc := mfderiv_comp p (F.symm.contMDiff.mdifferentiable (by decide) (F p)) (F.contMDiff.mdifferentiable (by decide) p)
  have he : F.symm ∘ F = id := by funext z; simp
  rw [he, mfderiv_id] at hc
  intro u v huv
  have hu := DFunLike.congr_fun hc u
  have hv := DFunLike.congr_fun hc v
  change u = mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E n) F.symm (F p) (L u) at hu
  change v = mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E n) F.symm (F p) (L v) at hv
  exact hu.trans ((congrArg _ huv).trans hv.symm)
theorem OMA.solution : type_of% @OMA.S_mo_260961.main := by
  intro n M inst cs hn hm g hg hs F
  constructor
  · intro h s hS x hx v hv
    rw [coordEq F g s hS]
    exact h _ (F.contMDiff.comp hS) x (regularComp F s hS x hx) v hv
  · intro h s hS x hx v hv
    have hT := F.symm.contMDiff.comp hS
    have hh := h _ hT x (regularComp F.symm s hS x hx) v hv
    rw [coordEq F g _ hT] at hh
    have he : F ∘ (F.symm ∘ s) = s := by funext z; simp
    rwa [he] at hh
