import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Uniruledness.AbelianCover.ComplexAnnulusStokes
import Uniruledness.AbelianCover.ExplicitWallChernPeriods

/-!
# A smooth connection model for the Chern period of an algebraic wall line
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Complex Filter MeasureTheory Metric Set Uniruledness.AppendixA
open scoped Interval Topology

noncomputable section

private def wallCutoff (z : ℂ) : ℝ :=
  Real.smoothTransition (Complex.normSq z - 1)

/-- The local coefficient of a smooth connection which is zero near
the origin and agrees with (n\,dz/z) outside the cutoff annulus. -/
def wallCutoffConnection (n : ℤ) (z : ℂ) : ℂ :=
  (wallCutoff z : ℂ) * ((n : ℂ) * z⁻¹)

private theorem wallCutoff_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : wallCutoff z = 0 := by
  unfold wallCutoff
  apply Real.smoothTransition.zero_of_nonpos
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg z]

private theorem wallCutoff_one {z : ℂ} (hz : ‖z‖ = 2) : wallCutoff z = 1 := by
  unfold wallCutoff
  apply Real.smoothTransition.one_of_one_le
  rw [Complex.normSq_eq_norm_sq, hz]
  norm_num

private theorem wallCutoff_normSq_contDiff : ContDiff ℝ 1 Complex.normSq := by
  have hre : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  change ContDiff ℝ 1 (fun z : ℂ => z.re * z.re + z.im * z.im)
  exact (hre.mul hre).add (him.mul him)

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
theorem wallCutoffConnection_contDiff (n : ℤ) : ContDiff ℝ 1 (wallCutoffConnection n) := by
  have hχ : ContDiff ℝ 1 wallCutoff := Real.smoothTransition.contDiff.comp
    (wallCutoff_normSq_contDiff.sub contDiff_const)
  have hχC : ContDiff ℝ 1 (fun z => (wallCutoff z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    have hNear : ∀ᶠ w : ℂ in 𝓝 0, w ∈ ball 0 1 :=
      ball_mem_nhds 0 (zero_lt_one : (0 : ℝ) < 1)
    have hZero : wallCutoffConnection n =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
      filter_upwards [hNear] with w hw
      have hw' : ‖w‖ ≤ 1 := le_of_lt (by simpa only [mem_ball, dist_zero_right] using hw)
      simp only [wallCutoffConnection, wallCutoff_zero hw', Complex.ofReal_zero, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hZero
  · exact hχC.contDiffAt.mul (contDiffAt_const.mul (contDiffAt_id.inv hz))

private theorem wallCutoffConnection_inner (n : ℤ) :
    (∮ z in C((0 : ℂ), 1), wallCutoffConnection n z) = 0 := by
  have h : EqOn (wallCutoffConnection n) (fun _ => (0 : ℂ)) (sphere 0 1) := by
    intro z hz
    have hn : ‖z‖ ≤ 1 := le_of_eq (by simpa only [mem_sphere, dist_zero_right] using hz)
    simp only [wallCutoffConnection, wallCutoff_zero hn, Complex.ofReal_zero, zero_mul]
  rw [circleIntegral.integral_congr (by norm_num) h]
  simp [circleIntegral]

private theorem wallCutoffConnection_outer (n : ℤ) :
    (∮ z in C((0 : ℂ), 2), wallCutoffConnection n z) = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by
  have h : EqOn (wallCutoffConnection n) (fun z => (n : ℂ) * z⁻¹) (sphere 0 2) := by
    intro z hz
    have hn : ‖z‖ = 2 := by simpa only [mem_sphere, dist_zero_right] using hz
    simp only [wallCutoffConnection, wallCutoff_one hn, Complex.ofReal_one, one_mul]
  rw [circleIntegral.integral_congr (by norm_num) h, circleIntegral.integral_const_mul, mul_comm]
  congr 1
  have hB : (0 : ℂ) ∈ ball 0 2 := by simp
  simpa only [sub_zero] using circleIntegral.integral_sub_inv_of_mem_ball hB

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exterior derivative of the cutoff connection has precisely the
period prescribed by its integral degree. The double integral uses
logarithmic coordinates on the annulus between radii one and two. -/
theorem wallCutoffConnection_curvature_integral (n : ℤ) :
    (∫ x : ℝ in 0..Real.log 2, ∫ y : ℝ in 0..2 * Real.pi,
      let w := Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)
      (w * star w) * complexFormExteriorDerivative (fderiv ℝ (wallCutoffConnection n) w)) =
      2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by
  let f := wallCutoffConnection n
  let R := [[(0 : ℝ), Real.log 2]] ×ℂ [[(0 : ℝ), 2 * Real.pi]]
  have hF : ContDiff ℝ 1 f := wallCutoffConnection_contDiff n
  have hD := hF.continuous_fderiv_apply (by norm_num)
  have h1 : Continuous (fun z : ℂ => (fderiv ℝ f z) 1) :=
    hD.comp (continuous_id.prodMk continuous_const)
  have hI : Continuous (fun z : ℂ => (fderiv ℝ f z) Complex.I) :=
    hD.comp (continuous_id.prodMk continuous_const)
  have hExt : Continuous (fun z : ℂ => complexFormExteriorDerivative (fderiv ℝ f z)) := by
    unfold complexFormExteriorDerivative
    exact (continuous_const.mul h1).sub hI
  have hInt : IntegrableOn (fun z : ℂ => (Complex.exp z * star (Complex.exp z)) *
      complexFormExteriorDerivative (fderiv ℝ f (Complex.exp z))) R := by
    have hCont : Continuous (fun z : ℂ => (Complex.exp z * star (Complex.exp z)) *
        complexFormExteriorDerivative (fderiv ℝ f (Complex.exp z))) :=
      (Complex.continuous_exp.mul Complex.continuous_exp.star).mul (hExt.comp Complex.continuous_exp)
    have hEq : R = Complex.equivRealProdCLM.symm ''
        ([[(0 : ℝ), Real.log 2]] ×ˢ [[(0 : ℝ), 2 * Real.pi]]) := by
      ext z
      constructor
      · intro hz
        exact ⟨Complex.equivRealProdCLM z, hz, Complex.equivRealProdCLM.symm_apply_apply z⟩
      · rintro ⟨z, hz, rfl⟩
        exact hz
    have hCompact : IsCompact R := by
      rw [hEq]
      exact (isCompact_uIcc.prod isCompact_uIcc).image Complex.equivRealProdCLM.symm.continuous
    exact hCont.continuousOn.integrableOn_compact hCompact
  have h := circleIntegral_annulus_stokes f (hF.differentiable (by norm_num)) 0 (Real.log 2) hInt
  rw [Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  change (∮ z in C((0 : ℂ), 2), wallCutoffConnection n z) -
      (∮ z in C((0 : ℂ), 1), wallCutoffConnection n z) = _ at h
  rw [wallCutoffConnection_outer, wallCutoffConnection_inner, sub_zero] at h
  exact h.symm

/-- Curvature period of the radial connection built from the degree
of a wall line bundle. -/
def wallLineCutoffCurvaturePeriod {w : WallIndex} {M : (wallCurve ℂ w).Modules}
    (E : WallAffineFrames ℂ M) : ℂ :=
  ∫ x : ℝ in 0..Real.log 2, ∫ y : ℝ in 0..2 * Real.pi,
    let z := Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)
    (z * star z) * complexFormExteriorDerivative
      (fderiv ℝ (wallCutoffConnection (wallLineBundleDegree ℂ E)) z)

/-- The radial curvature period equals the contour period of the
actual frame transition, for any positive contour radius. -/
theorem wallLineCutoffCurvaturePeriod_eq_transitionPeriod
    {w : WallIndex} {M : (wallCurve ℂ w).Modules} (E : WallAffineFrames ℂ M)
    {r : ℝ} (hr : 0 < r) :
    wallLineCutoffCurvaturePeriod E = wallTransitionPeriod E r := by
  unfold wallLineCutoffCurvaturePeriod wallTransitionPeriod
  rw [wallCutoffConnection_curvature_integral, integral_wallLineBundle_transition_degree E hr]

end

end Uniruledness.AbelianCover
