import Uniruledness.AbelianCover.HermitianTripleCurvatureVanishing
import Uniruledness.AbelianCover.NormalizationExceptionalProjectiveSurfacePairing

/-!
# Toric nonface relations for the analytic cubic on the cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry MeasureTheory Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

local instance toricTripleBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance toricTripleBaseCharZero : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev M := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev G := ULift CoverCharacter
private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart
private abbrev A (R : NormalizationExceptionalDivisorAtlas) := holomorphicAtlasDerivative (c R)

/-- Rays that do not lie in a single maximal cone have no common complex boundary point. -/
theorem toricRayBoundary_no_common_point_of_nonface (r : Fin 3 → Fin 6)
    (h : ¬ ∃ i : MaximalChart, ∀ j, r j ∈ chartFacets i) (q : toricComplexPoints) :
    ∃ j, toricComplexPointSupport q ∉ rayBoundarySet ℂ (r j) := by
  obtain ⟨i, z, rfl⟩ := (toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1 q)
  have hI : ∃ j, r j ∉ chartFacets i := not_forall.mp (fun hI => h ⟨i, hI⟩)
  obtain ⟨j, hj⟩ := hI
  refine ⟨j, ?_⟩
  change toricComplexPointSupport (toricComplexVertexMap i z) ∉ rayBoundarySet ℂ (r j)
  rw [toricComplexVertexMap_mem_rayBoundary_iff, vertexChart_rayEquation_eq_one i (r j) hj, map_one]
  exact one_ne_zero

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

private theorem ambient_transition (i j : R.indices) (x : V) (hx : x ∈ ((c R i).symm.trans (c R j)).source) :
    AnalyticAt ℂ ((c R i).symm.trans (c R j)) x :=
  (R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real cubic of any toric nonface triple vanishes on the normalization. -/
theorem adaptedMixedCurvaturePairing_toric_nonface (b : Module.Basis (Fin 6) ℝ V) (r : Fin 3 → Fin 6)
    (h : ¬ ∃ i : MaximalChart, ∀ j, r j ∈ chartFacets i) :
    R.adaptedMixedCurvaturePairing b (R.adaptedToricDivisorCurvatureClass (boundaryDivisor (r 0)))
      (R.adaptedToricDivisorCurvatureClass (boundaryDivisor (r 1)))
      (R.adaptedToricDivisorCurvatureClass (boundaryDivisor (r 2))) = 0 := by
  let k (q : M) := (R.cover q).choose
  have hk (q : M) : q ∈ (c R (k q)).source := (R.cover q).choose_spec
  let hn (a : Fin 3) := ToricVertexChartData.transition_analyticAt_ne_zero R.toricVertexChartData (boundaryDivisor (r a))
  let m (a : Fin 3) := R.toricDivisorMetric (boundaryDivisor (r a))
  let s (a : Fin 3) := ToricVertexChartData.raySection R.toricVertexChartData (r a)
  have hNo (q : M) : ∃ a : Fin 3, (s a).coefficient (k q) (c R (k q) q) ≠ 0 := by
    obtain ⟨a, ha⟩ := toricRayBoundary_no_common_point_of_nonface r h (normalizationComplexProjection q)
    refine ⟨a, ?_⟩
    rw [ne_eq, ToricVertexChartData.raySection_vanishes_iff R.toricVertexChartData (r a) (k q)
      (c R (k q) q) ((c R (k q)).map_source (hk q)), (c R (k q)).left_inv (hk q)]
    exact ha
  let : Nonempty M := ⟨(normalizationComplexProjection_surjective (toricComplexVertexMap 0 0)).choose⟩
  exact atlasDeRhamTwoMixedCurvaturePairing_eq_zero_of_no_common_section_zero (μ := volume)
    b R.weight R.weight_sum R.weight_support (fun i j => (R.weight_smooth i j).of_le (by simp))
    R.ambient_transition (fun i j x hx => (R.ambient_transition i j x hx).differentiableAt.hasFDerivAt)
    (fun a i j x hx => (hn a i j x hx).1) (fun a i j x hx => (hn a i j x hx).2) m s k hk hNo

private theorem liftCoordinates_P_eq_rayTwo : liftCoordinates ⟨1, 0, 0⟩ = boundaryDivisor 2 := by
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ray-zero surface normalizes the toric cubic on the cover. Its 27
components give A P² = 27 after curvature normalization. -/
theorem adaptedMixedCurvaturePairing_toric_rayZero_P_square (k : Fin 3)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source,
        toricKummerCoverMap ℂ (hBranchRatio ℂ) (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
          Nonempty (NormalizationRayZeroFrameData R i)) :
    R.adaptedMixedCurvaturePairing (rayZeroNormalRealBasis k toricProjectiveRealBasis)
      (R.adaptedToricDivisorCurvatureClass (boundaryDivisor 0))
      (R.adaptedToricDivisorCurvatureClass (boundaryDivisor 2))
      (R.adaptedToricDivisorCurvatureClass (boundaryDivisor 2)) = 27 * (-4 * Real.pi) ^ 3 := by
  let P := R.adaptedToricDivisorCurvatureClass (boundaryDivisor 2)
  obtain ⟨F, hF⟩ := R.adaptedMixedCurvaturePairing_boundaryPreimage k toricProjectiveRealBasis hAdapted P P
  rw [R.adaptedToricRayCurvatureClass_eq_boundaryPreimage hAdapted]
  refine hF.trans ?_
  have hP (a : G) : (F a).restrictDeRhamTwo P = (F a).boundaryDeRhamTwo (liftCoordinates ⟨1, 0, 0⟩) := by
    rw [liftCoordinates_P_eq_rayTwo]
    exact (F a).restrictDeRhamTwo_adaptedToricDivisorCurvatureClass _
  simp_rw [hP, ExceptionalSheetBoundaryAtlas.surfacePairing_boundaryP_squared]
  have hc : Fintype.card G = 27 := (Fintype.card_ulift CoverCharacter).trans coverCharacter_card
  rw [Finset.sum_const, Finset.card_univ, hc]
  norm_num [nsmul_eq_mul]
  ring

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
