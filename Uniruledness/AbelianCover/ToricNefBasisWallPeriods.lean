import Uniruledness.AbelianCover.ToricNefBasisKahlerClasses
import Uniruledness.AbelianCover.ToricWallDeRhamPeriod
import Uniruledness.AbelianCover.ToricWallComplexDivisorFrame
import Uniruledness.AbelianCover.WallRealCurvatureArea

/-!
# Actual wall periods of the toric nef basis
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory ContinuousAlternatingMap Filter LaurentPolynomial
  MeasureTheory Metric Set Uniruledness.AppendixA
open scoped BigOperators ContDiff Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev C := toricComplexVertexChart
private abbrev A (i j : MaximalChart) (x : V) := fderiv ℂ ((C i).symm.trans (C j)) x
private abbrev L (w : WallIndex) (e : Fin 2) := wallComplexAffineAxis w e

private def wallDensity (k : Fin 3) (w : WallIndex) (e : Fin 2) (z : ℂ) : ℝ :=
  (toricNefBasisMetric k).density (wallChart w e) (L w e z)

private theorem wallDensity_pos (k : Fin 3) (w : WallIndex) (e : Fin 2) (z : ℂ) :
    0 < wallDensity k w e z :=
  inv_pos.mpr (toricNefLocalDensity_pos k _ _)

private theorem density_smooth (k : Fin 3) (i : MaximalChart) :
    ContDiff ℝ 2 ((toricNefBasisMetric k).density i) := by
  have h := (toricNefBasisMetric k).smooth i
  rw [toricComplexVertexChart_target_univ,contDiffOn_univ] at h
  exact h.of_le (by simp)

private theorem wallDensity_smooth (k : Fin 3) (w : WallIndex) (e : Fin 2) :
    ContDiff ℝ 2 (wallDensity k w e) :=
  (density_smooth k _).comp ((L w e).restrictScalars ℝ).contDiff

private abbrev frameValue (k : Fin 3) (w : WallIndex) (z : ℂ) :=
  complexLaurentValue
    (specStructureModuleIsoUnit ((divisorWallLaurentFrame ℂ (toricNefBasisDivisor k) w 1).symm ≪≫
      divisorWallLaurentFrame ℂ (toricNefBasisDivisor k) w 0)) z

private theorem frameValue_ne_zero (k : Fin 3) (w : WallIndex) (z : ℂ) (hz : z ≠ 0) :
    frameValue k w z ≠ 0 := by
  unfold frameValue
  rw [divisorWallLaurentFrame_eq_T]
  have hEval (n : ℤ) : complexLaurentValue (LaurentPolynomial.T n) z = z ^ n := by
    simpa only [map_one, one_mul] using complexLaurentValue_monomial (1 : ℂ) n z
  rw [hEval]
  exact zpow_ne_zero _ hz

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem wallDensity_inv (k : Fin 3) (w : WallIndex) (z : ℂ) (hz : z ≠ 0) :
    wallDensity k w 1 z⁻¹ = wallDensity k w 0 z * Complex.normSq (frameValue k w z) := by
  let p := toricComplexVertexMap (wallChart w 0) (L w 0 z)
  have hp : p = toricComplexVertexMap (wallChart w 1) (L w 1 z⁻¹) :=
    toricWallAffineParametrization_inv w z hz
  have h₀ : p ∈ (C (wallChart w 0)).source := by
    rw [toricComplexVertexChart_source]
    exact mem_range_self _
  have h₁ : p ∈ (C (wallChart w 1)).source := by
    rw [hp,toricComplexVertexChart_source]
    exact mem_range_self _
  have hCoord₀ : C (wallChart w 0) p = L w 0 z := toricComplexVertexChart_apply_vertexMap _ _
  have hCoord₁ : C (wallChart w 1) p = L w 1 z⁻¹ := by rw [hp,toricComplexVertexChart_apply_vertexMap]
  have h := (toricNefBasisMetric k).transition _ _ p h₀ h₁
  rw [hCoord₀,hCoord₁,toricComplexDivisorFrameChange_wall (toricNefBasisDivisor k) w z hz,Complex.normSq_inv] at h
  change wallDensity k w 0 z = wallDensity k w 1 z⁻¹ * (Complex.normSq (frameValue k w z))⁻¹ at h
  rw [h,mul_assoc,inv_mul_cancel₀ (Complex.normSq_pos.mpr (frameValue_ne_zero k w z hz)).ne',mul_one]

private theorem wallDensity_transition (k : Fin 3) (w : WallIndex) :
    wallHermitianDensityTransition (divisorWallAffineFrame ℂ (toricNefBasisDivisor k) w)
      (wallDensity k w 0) (wallDensity k w 1) := by
  intro z hz
  have hNe : z ≠ 0 := by rintro rfl; simp at hz
  filter_upwards [(isOpen_ne : IsOpen {x : ℂ | x ≠ 0}).eventually_mem hNe] with t ht
  exact wallDensity_inv k w t ht

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem wallChernForm_area (k : Fin 3) (w : WallIndex) (e : Fin 2) (z : ℂ) :
    ((toricNefBasisChernForm k).val (wallChart w e) (L w e z)).compContinuousLinearMap
        ((L w e).restrictScalars ℝ) ![1,Complex.I] =
      -(1 / (4 * Real.pi)) * hermitianLineCurvature (wallDensity k w e) z ![1,Complex.I] := by
  let i := wallChart w e
  let m := (toricNefBasisMetric k).density i
  have hPos : 0 < m (L w e z) := wallDensity_pos k w e z
  have hLog : ContDiffAt ℝ 2 (fun y => Real.log (m y)) (L w e z) :=
    (density_smooth k i).contDiffAt.log hPos.ne'
  have h := extDeriv_complexPotentialOneForm_comp_of_holomorphic hLog ((L w e).analyticAt z)
  rw [((L w e).hasFDerivAt.restrictScalars ℝ).fderiv] at h
  change hermitianLineCurvature (wallDensity k w e) z =
    (hermitianLineCurvature m (L w e z)).compContinuousLinearMap ((L w e).restrictScalars ℝ) at h
  change (1 / (4 * Real.pi)) * (-(hermitianLineCurvature m (L w e z)).compContinuousLinearMap
    ((L w e).restrictScalars ℝ) ![1,Complex.I]) = _
  rw [h]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The periods of the global Chern classes agree with the algebraic
Cartier degrees on every actual invariant wall. -/
theorem toricNefBasisChernClass_wallPeriod (k : Fin 3) (w : WallIndex) :
    toricWallDeRhamPeriod w (toricNefBasisChernClass k) =
      ((classCoordinates (toricNefBasisDivisor k)).dot (indexedWallRelation w).curveClass : ℝ) := by
  rw [toricNefBasisChernClass,toricWallDeRhamPeriod_mk]
  simp_rw [wallChernForm_area, integral_const_mul]
  rw [Fin.sum_univ_two,← mul_add]
  change wallHermitianCurvatureIntegral (wallDensity k w 0) (wallDensity k w 1) = _
  rw [wallHermitianCurvatureIntegral_eq_degree (divisorWallAffineFrame ℂ (toricNefBasisDivisor k) w)
    (wallDensity_smooth k w 0) (wallDensity_smooth k w 1) (wallDensity_pos k w 0) (wallDensity_pos k w 1)
    (wallDensity_transition k w),divisorModuleOnWall_degree_pairing,wallNumericalClass_eq_curveClass]

/-- The three coordinate walls give exactly the dual basis of periods. -/
def toricNefCoordinateWall (k : Fin 3) : WallIndex := ![0,9,3] k

theorem toricNefBasisChernClass_coordinatePeriod (j k : Fin 3) :
    toricWallDeRhamPeriod (toricNefCoordinateWall j) (toricNefBasisChernClass k) =
      if j = k then 1 else 0 := by
  rw [toricNefBasisChernClass_wallPeriod]
  fin_cases j <;> fin_cases k <;> norm_num [toricNefCoordinateWall,toricNefBasisDivisor,classCoordinates_lift,Ray.dot] <;> decide

/-- The three wall periods extract the coefficients of every
real combination of the actual Cartier basis Chern classes. -/
theorem toricNefBasisChernClass_combination_coordinatePeriod (a : Fin 3 → ℝ) (j : Fin 3) :
    toricWallDeRhamPeriod (toricNefCoordinateWall j) (∑ k : Fin 3, a k • toricNefBasisChernClass k) = a j := by
  rw [_root_.map_sum]
  simp only [map_smul,toricNefBasisChernClass_coordinatePeriod,smul_eq_mul,mul_ite,mul_one,mul_zero]
  fin_cases j <;> simp [Fin.sum_univ_three]

/-- On the span of P, Q and H the actual Kähler cone is precisely the
strict positive coordinate octant. -/
theorem toricNefBasisChernClass_combination_mem_kahler_iff (a : Fin 3 → ℝ) :
    (∑ k : Fin 3, a k • toricNefBasisChernClass k) ∈ kahlerChartClasses C A ↔ ∀ k, 0 < a k := by
  constructor
  · intro h k
    have hPos := toricWallDeRhamPeriod_pos_of_kahler (toricNefCoordinateWall k) _ h
    rwa [toricNefBasisChernClass_combination_coordinatePeriod] at hPos
  · exact toricNefBasisChernClass_positiveCombination_mem_kahler a

/-- Each combination of the three classes has unique coefficients. -/
theorem toricNefBasisChernClass_combination_injective :
    Function.Injective (fun a : Fin 3 → ℝ => ∑ k : Fin 3, a k • toricNefBasisChernClass k) := by
  intro a b h
  funext j
  have hj := congrArg (toricWallDeRhamPeriod (toricNefCoordinateWall j)) h
  simpa only [toricNefBasisChernClass_combination_coordinatePeriod] using hj

end
end Uniruledness.AbelianCover
