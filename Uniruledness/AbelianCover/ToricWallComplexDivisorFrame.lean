import Uniruledness.AbelianCover.ToricComplexCartierCocycle
import Uniruledness.AbelianCover.WallComplexAffineCoordinates
import Uniruledness.AbelianCover.WallLaurentCircleIntegral
import Uniruledness.AppendixA.WallGeometricFrameUnits

/-!
# Evaluating an invariant-divisor transition in the complex wall parameter
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory LaurentPolynomial Uniruledness.AppendixA

noncomputable section

private def axisOverlapEvaluation (w : WallIndex) (z : ℂ) (hz : z ≠ 0) :
    ChartRing ℂ (wallRays w) →+* ℂ :=
  (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z hz)).comp (wallOverlapEvaluation ℂ w).toRingHom

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem axisOverlapEvaluation_left (w : WallIndex) (z : ℂ) (hz : z ≠ 0) :
    (axisOverlapEvaluation w z hz).comp (restrictChartRing ℂ (wallRays_subset_chart w 0)).toRingHom =
      toricComplexChartEvaluation (wallChart w 0) (wallComplexAffineAxis w 0 z) := by
  apply RingHom.ext
  intro r
  change LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z hz)
    ((wallOverlapEvaluation ℂ w) ((restrictChartRing ℂ (wallRays_subset_chart w 0)) r)) = _
  have h := DFunLike.congr_fun (wallOverlapEvaluation_left ℂ w) r
  change (wallOverlapEvaluation ℂ w) ((restrictChartRing ℂ (wallRays_subset_chart w 0)) r) =
    Polynomial.toLaurent (wallChartEvaluation ℂ w 0 r) at h
  rw [h, LaurentPolynomial.eval₂_toLaurent]
  exact wallComplexAffineAxis_evaluation w 0 z r

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the left wall coordinate the geometric frame factor is the inverse of the evaluated Laurent unit. -/
theorem toricComplexDivisorFrameChange_wall (d : InvariantDivisor) (w : WallIndex)
    (z : ℂ) (hz : z ≠ 0) :
    toricComplexDivisorFrameChange d (wallChart w 0) (wallChart w 1) (wallComplexAffineAxis w 0 z) =
      (complexLaurentValue
        (specStructureModuleIsoUnit ((divisorWallLaurentFrame ℂ d w 1).symm ≪≫ divisorWallLaurentFrame ℂ d w 0)) z)⁻¹ := by
  let s := chartOverlap (wallChart w 0) (wallChart w 1)
  have hS : wallRays w ⊆ s := (wallCharts_inter w).ge
  let e : ChartRing ℂ s →+* ℂ :=
    (axisOverlapEvaluation w z hz).comp (restrictChartRing ℂ hS).toRingHom
  have he : e.comp (restrictChartRing ℂ Finset.inter_subset_left).toRingHom =
      toricComplexChartEvaluation (wallChart w 0) (wallComplexAffineAxis w 0 z) := by
    change ((axisOverlapEvaluation w z hz).comp (restrictChartRing ℂ hS).toRingHom).comp
      (restrictChartRing ℂ Finset.inter_subset_left).toRingHom = _
    rw [RingHom.comp_assoc]
    change (axisOverlapEvaluation w z hz).comp
      (((restrictChartRing ℂ hS).comp (restrictChartRing ℂ Finset.inter_subset_left)).toRingHom) = _
    rw [← restrictChartRing_comp]
    exact axisOverlapEvaluation_left w z hz
  rw [(toricComplexDivisorFrameChange_eq_evaluation d (wallChart w 0) (wallChart w 1)
    (wallComplexAffineAxis w 0 z) e he).2]
  congr 1
  have hRestrict := congrArg (fun u : (ChartRing ℂ (wallRays w))ˣ => (u : ChartRing ℂ (wallRays w)))
    (divisorTransition_restrict ℂ d hS Finset.inter_subset_left Finset.inter_subset_right)
  change (restrictChartRing ℂ hS) ((divisorUnitCocycle ℂ d).unit (wallChart w 0) (wallChart w 1)) =
    (divisorTransition ℂ d (wallRays_subset_chart w 0) (wallRays_subset_chart w 1) :
      ChartRing ℂ (wallRays w)) at hRestrict
  have hEval : e ((divisorUnitCocycle ℂ d).unit (wallChart w 0) (wallChart w 1)) =
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z hz) (wallDivisorTransition ℂ d w) := by
    change axisOverlapEvaluation w z hz
      ((restrictChartRing ℂ hS) ((divisorUnitCocycle ℂ d).unit (wallChart w 0) (wallChart w 1))) = _
    rw [hRestrict]
    rfl
  rw [hEval, wallDivisorTransition_eq_T, divisorWallLaurentFrame_eq_T, LaurentPolynomial.eval₂_T,
    Units.val_zpow_eq_zpow_val]
  symm
  simpa only [Units.val_mk0, map_one, one_mul] using
    complexLaurentValue_monomial (1 : ℂ) (∑ a, d a * (indexedWallRelation w).coefficient a) z

end

end Uniruledness.AbelianCover
