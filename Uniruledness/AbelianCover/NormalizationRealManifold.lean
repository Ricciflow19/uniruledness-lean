import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.RingTheory.Norm.Transitivity
import Uniruledness.AbelianCover.NormalizationComplexAnalyticAtlas

/-!
# The oriented real coordinate atlas of the normalization
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- The holomorphic atlas of the normalization also defines its real
analytic manifold structure, with real dimension six. -/
theorem normalizationComplexPoints_isRealManifold :
    letI := normalizationComplexAnalyticChartedSpace
    IsManifold (𝓘(ℝ, V)) ω normalizationComplexPoints := by
  letI := normalizationComplexAnalyticChartedSpace
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨q, rfl⟩ := he
  obtain ⟨r, rfl⟩ := he'
  let A := (normalizationComplexPoint_has_analyticChart q).choose
  let B := (normalizationComplexPoint_has_analyticChart r).choose
  intro z hz
  have h : z ∈ (A.chart.symm.trans B.chart).source := hz.1
  rw [OpenPartialHomeomorph.trans_source] at h
  have hAna : AnalyticAt ℝ (fun v => B.chart (A.chart.symm v)) z :=
    (A.transition_analyticAt B z h.1 h.2).restrictScalars
  exact hAna.contDiffAt.contDiffWithinAt

theorem normalizationRealChart_finrank : Module.finrank ℝ V = 6 := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex]

private theorem complex_algebraNorm_eq_normSq (z : ℂ) : Algebra.norm ℝ z = Complex.normSq z := by
  change Algebra.norm ℝ z = z.re * z.re + z.im * z.im
  rw [Algebra.norm_eq_matrix_det Complex.basisOneI z, Matrix.det_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, Complex.coe_basisOneI_repr, Complex.mul_re, Complex.mul_im]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Changes between the chosen complex charts have positive real
Jacobian determinants. -/
theorem NormalizationComplexAnalyticChart.real_transition_det_pos
    (A B : NormalizationComplexAnalyticChart) (z : V)
    (hz : z ∈ (A.chart.symm.trans B.chart).source) :
    0 < (fderiv ℝ (fun v => B.chart (A.chart.symm v)) z).toLinearMap.det := by
  let F : V → V := fun v => B.chart (A.chart.symm v)
  let G : V → V := fun v => A.chart (B.chart.symm v)
  have hDom (v : V) (hv : v ∈ (A.chart.symm.trans B.chart).source) :
      v ∈ A.chart.target ∧ A.chart.symm v ∈ B.chart.source := by
    rwa [OpenPartialHomeomorph.trans_source] at hv
  have h := hDom z hz
  have hF : AnalyticAt ℂ F z := A.transition_analyticAt B z h.1 h.2
  have hG : AnalyticAt ℂ G (F z) := by
    apply B.transition_analyticAt A
    · exact B.chart.map_source h.2
    · change B.chart.symm (B.chart (A.chart.symm z)) ∈ A.chart.source
      rw [B.chart.left_inv h.2]
      exact A.chart.map_target h.1
  have hNear : G ∘ F =ᶠ[𝓝 z] id := by
    filter_upwards [(A.chart.symm.trans B.chart).open_source.eventually_mem hz] with v hv
    have hV := hDom v hv
    change A.chart (B.chart.symm (B.chart (A.chart.symm v))) = v
    rw [B.chart.left_inv hV.2, A.chart.right_inv hV.1]
  have hFD : HasFDerivAt F (fderiv ℂ F z) z := hF.differentiableAt.hasFDerivAt
  have hGD : HasFDerivAt G (fderiv ℂ G (F z)) (F z) := hG.differentiableAt.hasFDerivAt
  have hChain : (fderiv ℂ G (F z)).comp (fderiv ℂ F z) = ContinuousLinearMap.id ℂ V := by
    rw [← (hGD.comp z hFD).fderiv, hNear.fderiv_eq (𝕜 := ℂ), fderiv_id]
  have hNonzero : (fderiv ℂ F z).toLinearMap.det ≠ 0 := by
    intro hZero
    have hEq := congrArg (fun L : V →L[ℂ] V => L.toLinearMap.det) hChain
    change ((fderiv ℂ G (F z)).toLinearMap.comp (fderiv ℂ F z).toLinearMap).det =
      (LinearMap.id : V →ₗ[ℂ] V).det at hEq
    rw [LinearMap.det_comp, hZero, mul_zero, LinearMap.det_id] at hEq
    exact zero_ne_one hEq
  change 0 < (fderiv ℝ F z).toLinearMap.det
  rw [(hFD.restrictScalars ℝ).fderiv]
  change 0 < ((fderiv ℂ F z).toLinearMap.restrictScalars ℝ).det
  rw [LinearMap.det_restrictScalars, complex_algebraNorm_eq_normSq, Complex.normSq_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr hNonzero) 2

end

end Uniruledness.AbelianCover
