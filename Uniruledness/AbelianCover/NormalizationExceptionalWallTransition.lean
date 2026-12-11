import Uniruledness.AbelianCover.NormalizationExceptionalWallComplexLift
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

private theorem exceptionalWallAxis_coordinates (e : Fin 2) (z : ℂ) :
    wallComplexAffineAxis 0 e z = axis z := by
  have hAxis : wallAxis 0 e = 2 := by fin_cases e <;> decide
  funext k
  rw [wallComplexAffineAxis_apply, hAxis]
  fin_cases k <;> simp

private theorem exceptionalWallTransition_axis (z : ℂ) :
    toricExceptionalWallTransition (axis z) = axis z⁻¹ := by
  simp [toricExceptionalWallTransition]

private theorem exceptionalWallBase_left (z : ℂ) :
    exceptionalWallBaseParametrization 0 z = toricComplexVertexMap 4 (axis z) := by
  change toricComplexVertexMap (wallChart 0 0) (wallComplexAffineAxis 0 0 z) = _
  rw [show wallChart 0 0 = 4 by decide, exceptionalWallAxis_coordinates]

private theorem exceptionalWallBase_right (z : ℂ) :
    exceptionalWallBaseParametrization 1 z = toricComplexVertexMap 5 (axis z) := by
  change toricComplexVertexMap (wallChart 0 1) (wallComplexAffineAxis 0 1 z) = _
  rw [show wallChart 0 1 = 5 by decide, exceptionalWallAxis_coordinates]

/-- The two affine complex lifts agree by inversion on their overlap. -/
theorem normalizationExceptionalWallAffineLift_inv (z : ℂ) (hz : z ≠ 0) :
    normalizationExceptionalWallAffineLift 0 z = normalizationExceptionalWallAffineLift 1 z⁻¹ := by
  apply Subtype.ext
  apply Prod.ext
  · change (exceptionalWallBaseParametrization 0 z).val = (exceptionalWallBaseParametrization 1 z⁻¹).val
    apply congrArg (Subtype.val : toricComplexPoints → _)
    rw [exceptionalWallBase_left, exceptionalWallBase_right, ← exceptionalWallTransition_axis]
    exact toricExceptionalWallTransition_vertexMap (axis z) hz
  · rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 28000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the affine projection coordinates of the actual normalization,
the complex Jacobian along the common wall parameter is `-z⁻¹`. -/
theorem normalizationExceptionalWall_transition_det (z : ℂ) (hz : z ≠ 0) :
    let q := normalizationExceptionalWallAffineLift 0 z
    ∃ A B : NormalizationComplexAnalyticChart,
      q ∈ A.chart.source ∧ q ∈ B.chart.source ∧ A.baseIndex = 4 ∧ B.baseIndex = 5 ∧
      A.chart q = axis z ∧
      (fderiv ℂ (fun w => B.chart (A.chart.symm w)) (axis z)).toLinearMap.det = -z⁻¹ := by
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
    exact ⟨hAt ▸ A.chart.map_source hA, hInv.symm ▸ hB⟩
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
  change (fderiv ℂ (fun w => B.chart (A.chart.symm w)) u).toLinearMap.det = _
  rw [hEq.fderiv_eq (𝕜 := ℂ)]
  exact toricExceptionalWallTransition_det z hz

/-- The Laurent Jacobian on the common wall circle has no continuous
periodic square root. -/
theorem normalizationExceptionalWall_jacobian_no_periodicSquareRoot :
    ¬ ∃ f : ℝ → ℂ, Continuous f ∧ Function.Periodic f 1 ∧
      ∀ t, f t ^ 2 = -(Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t))⁻¹ := by
  rintro ⟨f, hf, hfPeriod, hSq⟩
  apply no_continuous_periodic_squareRoot_odd (-1) (by decide)
  refine ⟨fun t => f t / Complex.I, hf.div_const _, fun t => congrArg (· / Complex.I) (hfPeriod t), ?_⟩
  intro t
  rw [div_pow, hSq, Complex.I_sq, div_neg, div_one, neg_neg, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

end

end Uniruledness.AbelianCover
