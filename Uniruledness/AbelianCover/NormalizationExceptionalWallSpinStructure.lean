import Uniruledness.AbelianCover.CliffordSpinLinearAction
import Uniruledness.AbelianCover.ExceptionalWallSpinCovering
import Uniruledness.AbelianCover.NormalizationExceptionalWallDiscs
import Uniruledness.AbelianCover.NormalizationExceptionalWallOrientedFrames
import Uniruledness.AbelianCover.NormalizationExceptionalWallSpinObstruction

/-!
# No Spin structure restricts to the actual oriented wall frames
-/

namespace Uniruledness.AbelianCover

open Bundle CliffordAlgebra Matrix Module Uniruledness.AppendixA
open scoped ContDiff Manifold

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev E := Fin 3 × Fin 2 → ℝ
private abbrev J := Fin 3 × Fin 2
private abbrev D := Metric.closedBall (0 : ℂ) 1
private abbrev S := Metric.sphere (0 : ℂ) 1
private abbrev Q := exceptionalWallQuadraticForm

local instance wallSpinStructureCharts : ChartedSpace V normalizationComplexPoints := normalizationComplexAnalyticChartedSpace
local instance wallSpinStructureIsComplexManifold : IsManifold (𝓘(ℂ, V)) ω normalizationComplexPoints := normalizationComplexPoints_isManifold

/-- Evaluate real frame coordinates as an actual tangent vector. -/
def normalizationExceptionalWallFrameLinear {metric : ExceptionalWallGramMetric}
    (p : NormalizationExceptionalWallOrientedFrames metric) : E →ₗ[ℝ] V :=
  exceptionalWallRealBasis.constr ℝ (fun a => (p.val.2 a).2)

private theorem normalizationExceptionalWallFrameLinear_basis {metric : ExceptionalWallGramMetric}
    (p : NormalizationExceptionalWallOrientedFrames metric) (a : J) :
    normalizationExceptionalWallFrameLinear p (exceptionalWallRealBasis a) = (p.val.2 a).2 := by
  change (exceptionalWallRealBasis.constr ℝ (fun j => ((p.val.2 j).2 : V)))
    (exceptionalWallRealBasis a) = _
  exact exceptionalWallRealBasis.constr_basis ℝ _ a

private def normalizationWallProjectionLinear (e : Fin 2) (z : D) : V →ₗ[ℝ] E :=
  exceptionalWallComplexToReal.toLinearEquiv.toLinearMap.comp
    ((mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex (wallChart 0 e))
      (normalizationExceptionalWallAffineLift e z.val)).toLinearMap.restrictScalars ℝ)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationWallProjectionLinear_comp_discFrame (metric : ExceptionalWallGramMetric)
    (e : Fin 2) (z : D) :
    (normalizationWallProjectionLinear e z).comp
      (normalizationExceptionalWallFrameLinear (normalizationExceptionalWallDiscFrame metric e z)) =
      (metric.correction e z).mulVecLin := by
  let q := normalizationExceptionalWallAffineLift e z.val
  let i := wallChart 0 e
  let A := mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex i) q
  have hA : A.IsInvertible := normalizationProjectionInVertex_mfderiv_isInvertible i q
    (normalizationExceptionalWallAffineLift_unramified e z.val)
    (wallComplexAffineAxis 0 e z.val) (normalizationExceptionalWallAffineLift_projection e z.val)
  apply exceptionalWallRealBasis.ext
  intro a
  rw [LinearMap.comp_apply, normalizationExceptionalWallFrameLinear_basis, Matrix.mulVecLin_apply]
  have hBasis : exceptionalWallRealBasis a = Pi.single a 1 := by
    simp [exceptionalWallRealBasis, Pi.basisFun_apply]
  rw [hBasis]
  change exceptionalWallComplexToReal (A (A.inverse (exceptionalWallComplexToReal.symm
    ((metric.correction e z).col a)))) = metric.correction e z *ᵥ Pi.single a 1
  rw [hA.self_apply_inverse, exceptionalWallComplexToReal.apply_symm_apply, Matrix.mulVec_single_one]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationExceptionalWallDiscFrames_clutching
    (metric : ExceptionalWallGramMetric) (z : S) (u : E) (a : J)
    (h : normalizationExceptionalWallFrameLinear
        (normalizationExceptionalWallDiscFrame metric 1 (exceptionalWallRightBoundary z)) u =
      normalizationExceptionalWallFrameLinear
        (normalizationExceptionalWallDiscFrame metric 0 (exceptionalWallLeftBoundary z)) (exceptionalWallRealBasis a)) :
    u = exceptionalWallRealCoordinates
      (toricExceptionalWallDerivative z.val (exceptionalWallComplexAxis a)) := by
  let F := normalizationWallProjectionLinear 1 (exceptionalWallRightBoundary z)
  let N₀ := metric.correction 0 (exceptionalWallLeftBoundary z)
  let N₁ := metric.correction 1 (exceptionalWallRightBoundary z)
  let U := exceptionalWallEquatorMatrix z
  let v := exceptionalWallComplexToReal.symm (N₀.col a)
  have hFR := normalizationWallProjectionLinear_comp_discFrame metric 1 (exceptionalWallRightBoundary z)
  have hActual : F (normalizationExceptionalWallFrameLinear
        (normalizationExceptionalWallDiscFrame metric 0 (exceptionalWallLeftBoundary z)) (exceptionalWallRealBasis a)) =
      normalizationExceptionalWallRealTransition z.val v := by
    rw [normalizationExceptionalWallFrameLinear_basis]
    change exceptionalWallComplexToReal
      (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex 5)
        (normalizationExceptionalWallAffineLift 1 (exceptionalWallRightBoundary z).val)
        ((mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex 4)
          (normalizationExceptionalWallAffineLift 0 z.val)).inverse v)) = _
    rw [← normalizationExceptionalWallBoundaries_agree z] <;> rfl
  have hz : z.val ≠ 0 := by
    intro hz
    have hn : ‖z.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using z.property
    simpa [hz] using hn
  have hColumn : F (normalizationExceptionalWallFrameLinear
        (normalizationExceptionalWallDiscFrame metric 0 (exceptionalWallLeftBoundary z)) (exceptionalWallRealBasis a)) =
      U *ᵥ N₀.col a := by
    rw [hActual, normalizationExceptionalWallRealTransition_eq z.val hz, ← exceptionalWallEquatorMatrix_mulVec]
    change U *ᵥ exceptionalWallComplexToReal (exceptionalWallComplexToReal.symm (N₀.col a)) = _
    rw [exceptionalWallComplexToReal.apply_symm_apply]
  let L := N₁ᴴ * metric.gram 1 (exceptionalWallRightBoundary z)
  have hLN : L * N₁ = 1 := metric.correction_orthonormal 1 (exceptionalWallRightBoundary z)
  have hN : Function.Injective (fun w : E => N₁ *ᵥ w) := by
    intro v w hvw
    have hL := congrArg (fun x : E => L *ᵥ x) hvw
    simpa only [Matrix.mulVec_mulVec, hLN, Matrix.one_mulVec] using hL
  change u = U.col a
  apply hN
  calc
    N₁ *ᵥ u = F (normalizationExceptionalWallFrameLinear
        (normalizationExceptionalWallDiscFrame metric 1 (exceptionalWallRightBoundary z)) u) :=
      (congrArg (fun L : E →ₗ[ℝ] E => L u) hFR).symm
    _ = U *ᵥ N₀.col a := (congrArg F h).trans hColumn
    _ = U *ᵥ (N₀ *ᵥ Pi.single a 1) := by rw [Matrix.mulVec_single_one]
    _ = (U * N₀) *ᵥ Pi.single a 1 := Matrix.mulVec_mulVec _ _ _
    _ = (N₁ * U) *ᵥ Pi.single a 1 := by rw [metric.correction_boundary z]
    _ = N₁ *ᵥ U.col a := by rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]

/-- Pairs of Spin frames over the same wall point. -/
abbrev NormalizationExceptionalWallSpinPairs {Lift : Type*} {metric : ExceptionalWallGramMetric}
    (p : Lift → NormalizationExceptionalWallOrientedFrames metric) :=
  {s : Lift × Lift // normalizationExceptionalWallFrameBase (p s.1) =
    normalizationExceptionalWallFrameBase (p s.2)}

/-- A Spin structure over the oriented orthonormal wall frames gives a
surjective covering and a continuous Spin difference on each fiber.
The difference acts by the change of tangent frames. -/
structure NormalizationExceptionalWallSpinStructure (metric : ExceptionalWallGramMetric)
    (Lift : Type*) [TopologicalSpace Lift] where
  projection : Lift → NormalizationExceptionalWallOrientedFrames metric
  isCovering : IsCoveringMap projection
  surjective : Function.Surjective projection
  difference : letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
    C(NormalizationExceptionalWallSpinPairs projection, CliffordAlgebra Q)
  difference_isSpin : ∀ s, difference s ∈ spinGroup Q
  difference_action : ∀ s (v : E),
    normalizationExceptionalWallFrameLinear (projection s.val.2)
      (cliffordSpinLinearAction Q exceptionalWallCliffordVector_injective
        ⟨difference s, difference_isSpin s⟩ v) =
      normalizationExceptionalWallFrameLinear (projection s.val.1) v

set_option maxRecDepth 4096 in
set_option maxHeartbeats 26000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual tangent bundle along the exceptional sphere admits no
Spin covering of its oriented orthonormal frames. -/
theorem normalizationExceptionalWall_has_no_spinStructure (metric : ExceptionalWallGramMetric)
    (Lift : Type*) [TopologicalSpace Lift] :
    IsEmpty (NormalizationExceptionalWallSpinStructure metric Lift) := by
  letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
  letI : SimplyConnectedSpace D := exceptionalWallUnitDisk_simplyConnected
  letI : LocallyPathConnectedSpace D := exceptionalWallUnitDisk_locallyPathConnected
  constructor
  intro P
  let f := normalizationExceptionalWallDiscFrame metric 0
  let g := normalizationExceptionalWallDiscFrame metric 1
  let W := ExceptionalWallFrameLiftPairs P.projection f g exceptionalWallLeftBoundary exceptionalWallRightBoundary
  have hp (a : W) : normalizationExceptionalWallFrameBase (P.projection a.val.2.1) =
      normalizationExceptionalWallFrameBase (P.projection a.val.2.2) := by
    rw [a.property.1, a.property.2]
    change normalizationExceptionalWallFrameBase
        (normalizationExceptionalWallDiscFrame metric 0 (exceptionalWallLeftBoundary a.val.1)) =
      normalizationExceptionalWallFrameBase
        (normalizationExceptionalWallDiscFrame metric 1 (exceptionalWallRightBoundary a.val.1))
    rw [normalizationExceptionalWallDiscFrame_base, normalizationExceptionalWallDiscFrame_base]
    exact normalizationExceptionalWallBoundaries_agree a.val.1
  let pair : C(W, NormalizationExceptionalWallSpinPairs P.projection) :=
    ⟨fun a => ⟨a.val.2, hp a⟩,
      (continuous_snd.comp continuous_subtype_val).subtype_mk hp⟩
  apply exceptionalWall_no_spinCoveringOnFrames P.projection P.isCovering P.surjective f g
    exceptionalWallLeftBoundary exceptionalWallRightBoundary
  refine ⟨P.difference.comp pair, fun a => P.difference_isSpin (pair a), ?_⟩
  intro a i j
  let b := pair a
  let u := cliffordSpinLinearAction Q exceptionalWallCliffordVector_injective
    ⟨P.difference b, P.difference_isSpin b⟩ (exceptionalWallRealBasis (i, j))
  have hAction := P.difference_action b (exceptionalWallRealBasis (i, j))
  change normalizationExceptionalWallFrameLinear (P.projection a.val.2.2) u =
    normalizationExceptionalWallFrameLinear (P.projection a.val.2.1) _ at hAction
  rw [a.property.1, a.property.2] at hAction
  have hColumn := normalizationExceptionalWallDiscFrames_clutching metric a.val.1 u (i, j) hAction
  exact (cliffordSpinLinearAction_ι Q exceptionalWallCliffordVector_injective
    ⟨P.difference b, P.difference_isSpin b⟩ (exceptionalWallRealBasis (i, j))).symm.trans
      (congrArg (ι Q) hColumn)

end

end Uniruledness.AbelianCover
