import Uniruledness.AbelianCover.NormalizationExceptionalWallGluing
import Uniruledness.AbelianCover.NormalizationUnramifiedAnalyticCharts
import Uniruledness.AbelianCover.OddCircleSquareRoot
import Uniruledness.AbelianCover.ToricExceptionalWallJacobian

/-!
# The ordinary canonical transition along the lifted exceptional wall
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev axis (z : ℂ) : V := ![0, 0, z]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 28000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the affine projection coordinates of the actual normalization,
the tangent transition along the common wall parameter is the explicit
diagonal derivative of the toric transition. -/
theorem normalizationExceptionalWall_chart_transition_fderiv (z : ℂ) (hz : z ≠ 0) :
    let q := normalizationExceptionalWallAffineLift 0 z
    ∃ A B : NormalizationComplexAnalyticChart,
      q ∈ A.chart.source ∧ q ∈ B.chart.source ∧ A.baseIndex = 4 ∧ B.baseIndex = 5 ∧
      A.chart q = axis z ∧
      fderiv ℂ (fun w => B.chart (A.chart.symm w)) (axis z) = toricExceptionalWallDerivative z := by
  dsimp only
  let q := normalizationExceptionalWallAffineLift 0 z
  let u := axis z
  have hQ : normalizationComplexProjection q ∈ toricComplexBranchComplement :=
    normalizationExceptionalWallAffineLift_unramified 0 z
  have hProj₀ : normalizationComplexProjection q = toricComplexVertexMap 4 u :=
    (normalizationExceptionalWallAffineLift_projection 0 z).trans (exceptionalWallBase_left z)
  have hProj₁ : normalizationComplexProjection q = toricComplexVertexMap 5 (toricExceptionalWallTransition u) :=
    hProj₀.trans (toricExceptionalWallTransition_vertexMap u hz)
  obtain ⟨A, hA, hAIndex, _, hAP⟩ :=
    normalizationComplexPoint_has_unramified_analyticProjectionChart_in_vertex q hQ 4 u hProj₀
  obtain ⟨B, hB, hBIndex, _, hBP⟩ :=
    normalizationComplexPoint_has_unramified_analyticProjectionChart_in_vertex q hQ 5
      (toricExceptionalWallTransition u) hProj₁
  have hAt : A.chart q = u := by
    have h := hAP (A.chart q) (A.chart.map_source hA)
    rw [A.chart.left_inv hA] at h
    exact (toricComplexVertexMap_openEmbedding 4).injective (h.symm.trans hProj₀)
  have hInv : A.chart.symm u = q := hAt ▸ A.chart.left_inv hA
  have hSource : u ∈ (A.chart.symm.trans B.chart).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hAt ▸ A.chart.map_source hA, ?_⟩
    change A.chart.symm u ∈ B.chart.source
    rwa [hInv]
  have hNonzero : u ∈ {v : V | v 2 ≠ 0} := hz
  have hOpen : IsOpen {v : V | v 2 ≠ 0} :=
    isOpen_compl_singleton.preimage (continuous_apply (2 : Fin 3))
  have hEq : (fun w => B.chart (A.chart.symm w)) =ᶠ[𝓝 u] toricExceptionalWallTransition := by
    filter_upwards [(A.chart.symm.trans B.chart).open_source.eventually_mem hSource,
      hOpen.eventually_mem hNonzero] with w hw hwNZ
    rw [OpenPartialHomeomorph.trans_source] at hw
    have hP := hBP _ (B.chart.map_source hw.2)
    rw [B.chart.left_inv hw.2] at hP
    exact (toricComplexVertexMap_openEmbedding 5).injective
      (hP.symm.trans ((hAP w hw.1).trans (toricExceptionalWallTransition_vertexMap w hwNZ)))
  refine ⟨A, B, hA, hB, hAIndex, hBIndex, hAt, ?_⟩
  change fderiv ℂ (fun w => B.chart (A.chart.symm w)) u = _
  rw [hEq.fderiv_eq (𝕜 := ℂ)]
  exact (toricExceptionalWallTransition_hasFDerivAt z hz).fderiv

/-- The actual tangent transition along the exceptional wall has
complex determinant `-z⁻¹`. -/
theorem normalizationExceptionalWall_transition_det (z : ℂ) (hz : z ≠ 0) :
    let q := normalizationExceptionalWallAffineLift 0 z
    ∃ A B : NormalizationComplexAnalyticChart,
      q ∈ A.chart.source ∧ q ∈ B.chart.source ∧ A.baseIndex = 4 ∧ B.baseIndex = 5 ∧
      A.chart q = axis z ∧
      (fderiv ℂ (fun w => B.chart (A.chart.symm w)) (axis z)).toLinearMap.det = -z⁻¹ := by
  obtain ⟨A, B, hA, hB, hAIndex, hBIndex, hAt, hD⟩ :=
    normalizationExceptionalWall_chart_transition_fderiv z hz
  refine ⟨A, B, hA, hB, hAIndex, hBIndex, hAt, ?_⟩
  rw [hD, ← (toricExceptionalWallTransition_hasFDerivAt z hz).fderiv]
  exact toricExceptionalWallTransition_det z hz

/-- The Laurent Jacobian on the common wall circle has no continuous
periodic square root. -/
theorem normalizationExceptionalWall_jacobian_no_periodicSquareRoot :
    ¬ ∃ f : ℝ → ℂ, Continuous f ∧ Function.Periodic f 1 ∧
      ∀ t, f t ^ 2 = -(Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t))⁻¹ := by
  rintro ⟨f, hf, hfPeriod, hSq⟩
  apply no_continuous_periodic_squareRoot_odd (-1) ⟨-1, by norm_num⟩
  refine ⟨fun t => f t / Complex.I, hf.div_const _, fun t => congrArg (· / Complex.I) (hfPeriod t), ?_⟩
  intro t
  rw [div_pow, hSq, Complex.I_sq, div_neg, div_one, neg_neg, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

end

end Uniruledness.AbelianCover
