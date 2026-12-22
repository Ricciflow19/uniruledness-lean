import Uniruledness.AbelianCover.NormalizationHWallToricDegrees
import Uniruledness.AbelianCover.NormalizationExceptionalSingleRestriction
import Uniruledness.AbelianCover.NormalizationKahlerChernRepresentation
import Uniruledness.AbelianCover.NormalizationQWallExceptionalDegrees

/-!
# Positivity of the H coordinate of a Kähler class
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev G := ULift CoverCharacter

local instance thirdKahlerCoordinateCharted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
private abbrev c (i : Z) := chartAt V i
private abbrev A := holomorphicAtlasDerivative c
private abbrev d (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart
private abbrev B (R : NormalizationExceptionalDivisorAtlas) := holomorphicAtlasDerivative (d R)

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas) (F : FermatCurveIntegrationAtlas)

set_option maxHeartbeats 3800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Fermat component misses each exceptional sheet, so all their
curvature classes pull back to zero on that curve. -/
theorem hWallPullback_curvatureClass_exceptional (a : G) :
    F.hWallPullback R.analyticChart R.cover (R.curvatureClass a) = 0 := by
  let S := R.exceptionalSheetSection a
  let m := R.exceptionalSheetMetric a
  let hG := R.exceptionalSheetTransition_analyticAt_ne_zero a
  have hOff (q : fermatProjectiveComplexCurve) :
      normalizationComplexPointSupport (hWallFermatLift q) ∉ (R.sheet a).ker.support := by
    intro h
    have hBase := (R.projection_mem_rayZero_iff_exists_sheet
      (normalizationComplexPointSupport (hWallFermatLift q))).mpr ⟨a, h⟩
    rw [← toricComplexPointSupport_normalizationProjection] at hBase
    exact hWallFermatLift_avoids_rayZero q hBase
  exact HolomorphicAtlasMap.pullback_lineCurvature_eq_zero_of_section
    (F.hWall_holomorphicAtlasMap R.analyticChart) F.transition_analyticAt
    (FermatCurveIntegrationAtlas.hWall_chartTransition_analyticAt R.analyticChart)
    (fun q => (R.cover q).choose_spec) (fun i j x hx => (hG i j x hx).1)
    (fun i j x hx => (hG i j x hx).2) m S
    (fun q j hj => R.exceptionalSheetSection_ne_zero a j (hWallFermatLift q) hj (hOff q))

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
theorem hWallPullback_adaptedToricBackground (x y z : ℝ) :
    F.hWallPullback R.analyticChart R.cover (R.adaptedToricBackground x y z) =
      (3 * z) • F.projectiveCurvatureClass := by
  let L := F.hWallPullback R.analyticChart R.cover
  change L (x • R.adaptedToricDivisorCurvatureClass (boundaryDivisor 2) +
    y • R.adaptedToricDivisorCurvatureClass (liftCoordinates ⟨0, 1, 0⟩) +
    z • R.adaptedToricDivisorCurvatureClass (boundaryDivisor 5)) = _
  rw [L.map_add, L.map_add, L.map_smul, L.map_smul, L.map_smul]
  change x • F.hWallPullback R.analyticChart R.cover (R.adaptedToricDivisorCurvatureClass (boundaryDivisor 2)) +
    y • F.hWallPullback R.analyticChart R.cover (R.adaptedToricDivisorCurvatureClass (liftCoordinates ⟨0, 1, 0⟩)) +
    z • F.hWallPullback R.analyticChart R.cover (R.adaptedToricDivisorCurvatureClass (boundaryDivisor 5)) = _
  simp only [R.hWallPullback_adaptedToricDivisorCurvatureClass F, hWallToricDegree_eq_z,
    show (classCoordinates (boundaryDivisor 2)).z = 0 by decide,
    show (classCoordinates (liftCoordinates ⟨0, 1, 0⟩)).z = 0 by decide,
    show (classCoordinates (boundaryDivisor 5)).z = 1 by decide,
    Int.cast_zero, Int.cast_one, mul_zero, mul_one, zero_smul, smul_zero, add_zero, zero_add,
    smul_smul, mul_comm z 3]

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
include F in
/-- Positivity on the immersed Fermat component detects the third
toric Kähler coordinate. -/
theorem thirdToricCoordinate_pos_of_kahler {α : AtlasDeRhamTwo (d R) (B R)}
    (hα : α ∈ kahlerChartClasses (d R) (B R)) (x y z : ℝ) (u : G → ℝ)
    (hCoords : (-4 * Real.pi) • α = R.adaptedToricBackground x y z + ∑ a, u a • R.curvatureClass a) :
    0 < z := by
  let L : AtlasDeRhamTwo (d R) (B R) →ₗ[ℝ] AtlasDeRhamTwo F.chart (holomorphicAtlasDerivative F.chart) :=
    F.hWallPullback R.analyticChart R.cover
  have hSum : L (∑ a : G, u a • R.curvatureClass a) = 0 := by
    rw [_root_.map_sum L]
    apply Finset.sum_eq_zero
    intro a _
    rw [L.map_smul, show L (R.curvatureClass a) = 0 from R.hWallPullback_curvatureClass_exceptional F a, smul_zero]
  have h := congrArg L hCoords
  rw [L.map_smul, L.map_add, hSum, add_zero] at h
  have hB : L (R.adaptedToricBackground x y z) = (3 * z) • F.projectiveCurvatureClass :=
    R.hWallPullback_adaptedToricBackground F x y z
  rw [hB] at h
  have hK : 0 < F.integral (L α) := F.hWallPeriod_pos_of_kahler R.analyticChart R.cover hα
  have hs : F.integral F.projectiveCurvatureClass < 0 := F.projectiveCurvature_integral_neg
  let P := F.integral
  have hEq := congrArg P h
  rw [P.map_smul, P.map_smul, smul_eq_mul, smul_eq_mul] at hEq
  have hProd : (3 * z) * F.integral F.projectiveCurvatureClass < 0 := by
    rw [← hEq]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) hK
  by_contra! hz
  exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hz) hs.le)) hProd

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In analytic dimension 29 every Kähler class has strictly positive
toric Chern coordinates and zero-sum exceptional coordinates. -/
theorem exists_positive_kahlerChernCoordinates_of_finrank
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (d R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i))
    (hDim : Module.finrank ℝ (realOneOneChartClasses c A) = 29)
    {α : AtlasDeRhamTwo c A} (hα : α ∈ kahlerChartClasses c A) :
    let β := normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover α
    ∃ (x y z : ℝ) (u : G → ℝ), 0 < x ∧ 0 < y ∧ 0 < z ∧ (∑ a, u a = 0) ∧
      (-4 * Real.pi) • β = R.adaptedToricBackground x y z + ∑ a, u a • R.curvatureClass a := by
  obtain ⟨F⟩ := fermatCurveIntegrationAtlas_nonempty
  obtain ⟨x, y, z, u, hx, hu, hClass⟩ := R.exists_kahlerChernCoordinates_of_finrank hAdapted hDim hα
  have hy := R.secondToricCoordinate_pos_of_kahler hAdapted hα x y z u hu hClass
  have hβ := normalizationDeRhamEquiv_refinedAtlas_mem_kahler R.analyticChart R.cover hα
  have hz := R.thirdToricCoordinate_pos_of_kahler F hβ x y z u hClass
  exact ⟨x, y, z, u, hx, hy, hz, hu, hClass⟩

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
