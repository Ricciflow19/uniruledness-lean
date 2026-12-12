import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Uniruledness.AbelianCover.ComplexPositiveFormPullback
import Uniruledness.AbelianCover.AnalyticComplexPotential

/-!
# Pulling back a chart two-form along a holomorphic curve
-/

namespace Uniruledness.AbelianCover

open Filter ContinuousAlternatingMap
open scoped ContDiff Topology

noncomputable section

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- Derivatives of a holomorphic curve in two charts are related by
the complex chart Jacobian. -/
theorem holomorphicCurve_fderiv_chart_transition
    (c d : OpenPartialHomeomorph X E) {L : ℂ → X} {z : ℂ}
    (hL : ContinuousAt L z) (hc : L z ∈ c.source)
    (hU : AnalyticAt ℂ (c ∘ L) z)
    (hT : AnalyticAt ℂ (c.symm.trans d) (c (L z))) :
    fderiv ℝ (d ∘ L) z = ((fderiv ℂ (c.symm.trans d) (c (L z))).restrictScalars ℝ).comp
      (fderiv ℝ (c ∘ L) z) := by
  let u := c ∘ L
  let v := d ∘ L
  let T := c.symm.trans d
  have hNear : v =ᶠ[𝓝 z] (T : E → E) ∘ u := by
    filter_upwards [hL.eventually (c.open_source.eventually_mem hc)] with w hw
    change d (L w) = d (c.symm (c (L w)))
    rw [c.left_inv hw]
  have hTR : HasFDerivAt T ((fderiv ℂ T (u z)).restrictScalars ℝ) (u z) :=
    hT.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hUR : HasFDerivAt u (fderiv ℝ u z) z := (hU.differentiableAt.restrictScalars ℝ).hasFDerivAt
  have hD := (hTR.comp z hUR).fderiv
  exact (hNear.fderiv_eq (𝕜 := ℝ)).trans hD

/-- A curve pulls back compatible two-form coefficients to the same
form in either source chart. -/
theorem holomorphicCurve_twoForm_pullback_eq_of_chart_transition
    (c d : OpenPartialHomeomorph X E) {L : ℂ → X} {z : ℂ}
    (hL : ContinuousAt L z) (hc : L z ∈ c.source) (hU : AnalyticAt ℂ (c ∘ L) z)
    (hT : AnalyticAt ℂ (c.symm.trans d) (c (L z))) (η ζ : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hForm : η = ζ.compContinuousLinearMap ((fderiv ℂ (c.symm.trans d) (c (L z))).restrictScalars ℝ)) :
    η.compContinuousLinearMap (fderiv ℝ (c ∘ L) z) = ζ.compContinuousLinearMap (fderiv ℝ (d ∘ L) z) := by
  rw [holomorphicCurve_fderiv_chart_transition c d hL hc hU hT, hForm]
  rfl

/-- The density of the pullback of a continuous two-form by a local
holomorphic parameter is continuous. -/
theorem holomorphicCurve_twoForm_area_continuousAt [CompleteSpace E]
    {u : ℂ → E} {z : ℂ} (hU : AnalyticAt ℂ u z)
    {η : ℂ → E [⋀^Fin 2]→L[ℝ] ℝ} (hη : ContinuousAt η z) :
    ContinuousAt (fun w => (η w).compContinuousLinearMap (fderiv ℝ u w) ![1, Complex.I]) z := by
  have hUR : ContDiffAt ℝ 2 u z := (hU.contDiffAt : ContDiffAt ℂ 2 u z).restrict_scalars ℝ
  have hD := hUR.continuousAt_fderiv (by norm_num)
  have hComp : Continuous
      (compContinuousLinearMapCLM : (ℂ →L[ℝ] E) → (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (ℂ [⋀^Fin 2]→L[ℝ] ℝ)) :=
    continuous_compContinuousLinearMapCLM
  have hForm := (hComp.continuousAt.comp hD).clm_apply hη
  exact (ContinuousAlternatingMap.apply ℝ ℂ ℝ ![1, Complex.I]).continuous.continuousAt.comp hForm

end

end Uniruledness.AbelianCover
