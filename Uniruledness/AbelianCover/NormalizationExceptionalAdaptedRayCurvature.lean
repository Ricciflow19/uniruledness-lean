import Uniruledness.AbelianCover.NormalizationExceptionalBoundaryCurvature
import Uniruledness.AbelianCover.ToricVertexChartRaySections

/-!
# The full exceptional line in the actual adapted charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev M := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

private abbrev s := ToricVertexChartData.raySection R.toricVertexChartData 0

private theorem productCoefficient_ne_zero (i : R.indices) (q : M) (hq : q ∈ (c R i).source)
    (hOff : p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) :
    R.boundaryPreimageSection.coefficient i (c R i q) ≠ 0 := by
  rw [R.boundaryPreimageSection_coefficient i q hq, ne_eq, R.productEquation_vanishes_iff i q hq,
    Scheme.IdealSheafData.support_comap]
  change p (normalizationComplexPointSupport q) ∉ ((rayBoundaryIdeal ℂ 0).support : Set (toricScheme ℂ))
  rwa [rayBoundaryIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]

private theorem rayCoefficient_ne_zero (i : R.indices) (q : M) (hq : q ∈ (c R i).source)
    (hOff : p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) :
    (s R).coefficient i (c R i q) ≠ 0 := by
  rw [ne_eq, ToricVertexChartData.raySection_vanishes_iff _ _ i _ ((c R i).map_source hq),
    (c R i).left_inv hq, toricComplexPointSupport_normalizationProjection]
  exact hOff

private theorem rayCoefficient_eq_normal (i : R.indices) (hi : Nonempty (NormalizationRayZeroFrameData R i))
    (x : V) : (s R).coefficient i x = x (Classical.choice hi).index := by
  let D := Classical.choice hi
  have h := R.toricVertexChartData_eq_of_normal hi
  have hFacet : chartFacet (R.toricVertexChartData i).vertex D.index = 0 := h.1 ▸ D.facet_eq
  rw [ToricVertexChartData.raySection_eq_coordinate _ _ i D.index hFacet, h.2]
  rfl

private def adaptedRayUnit (i : R.indices) (x : V) : ℂ := by
  classical
  exact if hi : Nonempty (NormalizationRayZeroFrameData R i) then (Classical.choice hi).factor x
  else (s R).coefficient i x / R.boundaryPreimageSection.coefficient i x

variable (hAdapted : ∀ i : R.indices,
  (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
    Nonempty (NormalizationRayZeroFrameData R i))

include hAdapted in
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem adaptedRayUnit_analyticAt_ne_zero (i : R.indices) (x : V) (hx : x ∈ (c R i).target) :
    AnalyticAt ℂ (R.adaptedRayUnit i) x ∧ R.adaptedRayUnit i x ≠ 0 := by
  classical
  by_cases hi : Nonempty (NormalizationRayZeroFrameData R i)
  · have hUnit : R.adaptedRayUnit i = (Classical.choice hi).factor := by
      funext y
      rw [adaptedRayUnit, dite_eq_left hi]
    rw [hUnit]
    exact (Classical.choice hi).factor_analyticAt_ne_zero x hx
  · let q := (c R i).symm x
    have hq : q ∈ (c R i).source := (c R i).map_target hx
    have hn := ((hAdapted i).resolve_right hi) q hq
    have hNum := R.rayCoefficient_ne_zero i q hq hn
    have hDen := R.productCoefficient_ne_zero i q hq hn
    rw [(c R i).right_inv hx] at hNum hDen
    have hUnit : R.adaptedRayUnit i = (s R).coefficient i / R.boundaryPreimageSection.coefficient i := by
      funext y
      rw [adaptedRayUnit, dite_eq_right hi]
      rfl
    rw [hUnit]
    constructor
    · exact ((s R).analyticAt i x hx).div (R.boundaryPreimageSection.analyticAt i x hx) hDen
    · change (s R).coefficient i x / R.boundaryPreimageSection.coefficient i x ≠ 0
      exact div_ne_zero hNum hDen

include hAdapted in
private theorem rayCoefficient_eq_unit_mul (i : R.indices) (q : M) (hq : q ∈ (c R i).source) :
    (s R).coefficient i (c R i q) =
      R.adaptedRayUnit i (c R i q) * R.boundaryPreimageSection.coefficient i (c R i q) := by
  classical
  by_cases hi : Nonempty (NormalizationRayZeroFrameData R i)
  · rw [R.rayCoefficient_eq_normal i hi, adaptedRayUnit, dite_eq_left hi, mul_comm]
    exact ((Classical.choice hi).boundaryPreimageSection_mul_factor _ ((c R i).map_source hq)).symm
  · rw [adaptedRayUnit, dite_eq_right hi,
      div_mul_cancel₀ _ (R.productCoefficient_ne_zero i q hq (((hAdapted i).resolve_right hi) q hq))]

include hAdapted in
set_option maxRecDepth 3072 in
set_option maxHeartbeats 2800000 in
set_option backward.isDefEq.respectTransparency false in
/-- In any adapted atlas the product of the genuine exceptional lines
has the curvature class of the pullback of the toric ray-zero line. -/
theorem adaptedToricRayCurvatureClass_eq_boundaryPreimage :
    R.adaptedToricDivisorCurvatureClass (boundaryDivisor 0) = R.boundaryPreimageCurvatureClass := by
  let h := ToricVertexChartData.transition_analyticAt_ne_zero R.toricVertexChartData (boundaryDivisor 0)
  let hT (i j : R.indices) (x : V) (hx : x ∈ ((c R i).symm.trans (c R j)).source) :
      AnalyticAt ℂ ((c R i).symm.trans (c R j)) x :=
    (R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2
  have hFrame := (s R).frameChange_of_unit_multiple R.boundaryPreimageSection R.adaptedRayUnit
    (fun i j x hx => (h i j x hx).1.continuousAt)
    (fun i j x hx => (R.boundaryPreimageTransition_analyticAt_ne_zero i j x hx).1.continuousAt)
    (fun i x hx => (R.adaptedRayUnit_analyticAt_ne_zero hAdapted i x hx).1.continuousAt)
    (R.rayCoefficient_eq_unit_mul hAdapted) normalizationComplexPoint_dense_rayZeroComplement
    (fun i q hq hOff => R.productCoefficient_ne_zero i q hq hOff)
  symm
  exact chartHermitianLineMetric_curvatureClass_eq_of_changeFrame (holomorphicAtlasDerivative (c R)) hT
    (fun i j x hx => (hT i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (h i j x hx).1) (fun i j x hx => (h i j x hx).2)
    (fun i j x hx => (R.boundaryPreimageTransition_analyticAt_ne_zero i j x hx).1)
    (fun i j x hx => (R.boundaryPreimageTransition_analyticAt_ne_zero i j x hx).2)
    (fun i x hx => (R.adaptedRayUnit_analyticAt_ne_zero hAdapted i x hx).1)
    (fun i x hx => (R.adaptedRayUnit_analyticAt_ne_zero hAdapted i x hx).2)
    hFrame (R.toricDivisorMetric (boundaryDivisor 0)) R.boundaryPreimageMetric

end NormalizationExceptionalDivisorAtlas

namespace ExceptionalSheetBoundaryAtlas

variable {R : NormalizationExceptionalDivisorAtlas} {a : ULift CoverCharacter} (F : ExceptionalSheetBoundaryAtlas R a)

/-- The full exceptional line restricts on each sheet to the ordinary
boundary normal line. -/
theorem restrictDeRhamTwo_boundaryPreimageCurvatureClass
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i)) :
    F.restrictDeRhamTwo R.boundaryPreimageCurvatureClass = F.boundaryDeRhamTwo (boundaryDivisor 0) := by
  rw [← R.adaptedToricRayCurvatureClass_eq_boundaryPreimage hAdapted]
  exact F.restrictDeRhamTwo_adaptedToricDivisorCurvatureClass _

/-- The normal line to each sheet has the restricted toric class (-2P). -/
theorem restrictDeRhamTwo_boundaryPreimageCurvatureClass_normal
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i)) :
    F.restrictDeRhamTwo R.boundaryPreimageCurvatureClass =
      (-2 : ℤ) • F.boundaryDeRhamTwo (liftCoordinates ⟨1, 0, 0⟩) := by
  rw [F.restrictDeRhamTwo_boundaryPreimageCurvatureClass hAdapted, boundaryDeRhamTwo,
    toricRayZeroDivisorCurvatureClass_normal, map_zsmul]
  rfl

end ExceptionalSheetBoundaryAtlas

end

end Uniruledness.AbelianCover
