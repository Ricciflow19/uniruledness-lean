import Uniruledness.AbelianCover.NormalizationExceptionalWallTangentTransition
import Uniruledness.AbelianCover.ToricExceptionalWallSpinObstruction

/-!
# The Spin obstruction for the actual normalization tangent transition
-/

namespace Uniruledness.AbelianCover

open CliffordAlgebra
open scoped Manifold

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Q := exceptionalWallQuadraticForm
private abbrev e := exceptionalWallRealBasis

/-- Change from the first tangent framing to the second by passing
through the actual tangent fiber of the normalization. -/
def normalizationExceptionalWallRealTransition (z : ℂ) (v : V) : Fin 3 × Fin 2 → ℝ := by
  letI := normalizationComplexAnalyticChartedSpace
  let q := normalizationExceptionalWallAffineLift 0 z
  let A := mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex 4) q
  let B := mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex 5) q
  exact exceptionalWallRealCoordinates (B (A.inverse v))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The change of the actual tangent framings is the realification of
the computed complex Jacobian. -/
theorem normalizationExceptionalWallRealTransition_eq (z : ℂ) (hz : z ≠ 0) (v : V) :
    normalizationExceptionalWallRealTransition z v =
      exceptionalWallRealCoordinates (toricExceptionalWallDerivative z v) := by
  letI := normalizationComplexAnalyticChartedSpace
  let q := normalizationExceptionalWallAffineLift 0 z
  let u : V := ![0, 0, z]
  have hBase : normalizationComplexProjection q = toricComplexVertexMap 4 u :=
    (normalizationExceptionalWallAffineLift_projection 0 z).trans (exceptionalWallBase_left z)
  have hInv := normalizationProjectionInVertex_mfderiv_isInvertible 4 q
    (normalizationExceptionalWallAffineLift_unramified 0 z) u hBase
  change exceptionalWallRealCoordinates
    (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex 5) q
      ((mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex 4) q).inverse v)) = _
  rw [normalizationExceptionalWall_projectionCoordinates_mfderiv z hz]
  change exceptionalWallRealCoordinates (toricExceptionalWallDerivative z
    (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex 4) q
      ((mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex 4) q).inverse v))) = _
  rw [hInv.self_apply_inverse]

/-- The actual tangent clutching map on the exceptional wall has no
continuous lift through the real Spin action. -/
theorem normalizationExceptionalWallRealTransition_no_spinLift :
    letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
    ¬ ∃ s : C(Metric.sphere (0 : ℂ) 1, CliffordAlgebra Q),
      (∀ z, s z ∈ spinGroup Q) ∧
      ∀ (z : Metric.sphere (0 : ℂ) 1) (i : Fin 3) (j : Fin 2),
        s z * ι Q (e (i, j)) * star (s z) =
          ι Q (normalizationExceptionalWallRealTransition z.val (exceptionalWallComplexAxis (i, j))) := by
  letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
  rintro ⟨s, hSpin, hAct⟩
  apply toricExceptionalWallDerivative_no_circleSpinLift
  refine ⟨s, hSpin, ?_⟩
  intro z i j
  have hz : z.val ≠ 0 := by
    intro h
    have hUnit : ‖z.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using z.property
    simpa [h] using hUnit
  exact (hAct z i j).trans (congrArg (ι Q) (normalizationExceptionalWallRealTransition_eq z.val hz _))

end

end Uniruledness.AbelianCover
