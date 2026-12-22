import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Basic

/-!
# Complex differentiation under a compact interval integral
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory Set
open scoped Interval

noncomputable section

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 4500000 in
/-- Joint real `C¹` regularity and holomorphic dependence on the
parameter imply holomorphic dependence of a compact interval integral. -/
theorem differentiableAt_complex_parametric_intervalIntegral
    {F : H → ℝ → E} {U : Set H} (hU : IsOpen U) {x : H} (hx : x ∈ U)
    {a b : ℝ} (hab : a ≤ b)
    (hSmooth : ContDiffOn ℝ 1 F.uncurry (U ×ˢ (univ : Set ℝ)))
    (hDiff : ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun y => F y t) U) :
    DifferentiableAt ℂ (fun y => ∫ t in a..b, F y t) x := by
  let ι := ContinuousLinearMap.inl ℝ H ℝ
  let R := ContinuousLinearMap.restrictScalarsIsometry ℂ H E ℝ ℝ
  have hOpen : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hSubset : U ×ˢ Icc a b ⊆ U ×ˢ (univ : Set ℝ) := prod_mono_right (subset_univ _)
  have hDerivative :
      ContinuousOn (fun p : H × ℝ => fderiv ℂ (fun y => F y p.2) p.1) (U ×ˢ Icc a b) := by
    apply R.isometry.comp_continuousOn_iff.mp
    have hReal : ContinuousOn (fun p : H × ℝ => (fderiv ℝ F.uncurry p).comp ι)
        (U ×ˢ (univ : Set ℝ)) :=
      (hSmooth.continuousOn_fderiv_of_isOpen hOpen le_rfl).clm_comp continuousOn_const
    refine (hReal.mono hSubset).congr ?_
    intro p hp
    have hℂ := (hDiff p.2 hp.2 p.1 hp.1).differentiableAt (hU.mem_nhds hp.1)
    have hF := (hSmooth p (hSubset hp)).contDiffAt (hOpen.mem_nhds (hSubset hp))
    have hι : HasFDerivAt (fun y : H => (y, p.2)) ι p.1 := by
      exact (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    have hChain := ((hF.differentiableAt (by norm_num)).hasFDerivAt.comp p.1 hι).fderiv
    change (fderiv ℂ (fun y => F y p.2) p.1).restrictScalars ℝ =
      (fderiv ℝ F.uncurry p).comp ι
    exact (hℂ.fderiv_restrictScalars (𝕜 := ℝ)).symm.trans hChain
  simp only [intervalIntegral.integral_of_le hab]
  exact (hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℂ) (μ := volume) (hU.mem_nhds hx) isCompact_Icc measurableSet_Ioc
    (by simp) Ioc_subset_Icc_self (hSmooth.continuousOn.mono hSubset) hDiff hDerivative).differentiableAt

end

end Uniruledness.AbelianCover
