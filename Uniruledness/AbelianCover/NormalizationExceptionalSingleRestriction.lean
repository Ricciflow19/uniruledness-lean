import Uniruledness.AbelianCover.NormalizationExceptionalBoundaryPairings
import Uniruledness.AbelianCover.NormalizationExceptionalProjectiveSurfacePairing

/-!
# The curvature restriction formula for an individual exceptional divisor
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory MeasureTheory Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

local instance singleRestrictionBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance singleRestrictionBaseCharZero : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev M := normalizationComplexPoints
private abbrev G := ULift CoverCharacter
private abbrev V := Fin 3 → ℂ
private abbrev X := Fin 2 → ℂ
private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart
private abbrev A (R : NormalizationExceptionalDivisorAtlas) := holomorphicAtlasDerivative (c R)

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

local instance singleRestriction_indices_decEq : DecidableEq R.indices := Classical.decEq _

private abbrev sectionTransitions (a : G) := schemeLineFrameTransitions
  (closedSubschemeIdealModule (R.sheet a).ker) R.algebraicOpen (R.frame a) ℂ (p ≫ toricStructureMap ℂ)

/-- The analytic transitions of the line of a single exceptional sheet. -/
abbrev exceptionalSheetTransition (a : G) := normalizationAnalyticAffineLineTransition R.algebraicOpen R.affineIntersection
  R.analyticChart (R.sectionTransitions a)

/-- The Hermitian metric of an exceptional sheet in the adapted charts. -/
abbrev exceptionalSheetMetric (a : G) : ChartHermitianLineMetric (c R) (R.exceptionalSheetTransition a) :=
  normalizationAnalyticIdealDivisorMetric R.algebraicOpen R.affineIntersection R.analyticChart R.subordinate
    R.weight R.weight_nonneg R.weight_sum R.weight_support R.weight_smooth (R.sheet a).ker (R.frame a)

/-- The canonical section cutting out an exceptional sheet. -/
abbrev exceptionalSheetSection (a : G) : ChartHolomorphicLineSection (c R) (R.exceptionalSheetTransition a) :=
  normalizationAnalyticIdealDivisorSection (R.sheet a).ker R.algebraicOpen R.affineIntersection (R.frame a)
    R.analyticChart R.subordinate

theorem exceptionalSheetSection_ne_zero (a : G) (i : R.indices) (q : M) (hq : q ∈ (c R i).source)
    (hOff : normalizationComplexPointSupport q ∉ (R.sheet a).ker.support) :
    (R.exceptionalSheetSection a).coefficient i (c R i q) ≠ 0 := by
  rw [ne_eq, normalizationAnalyticIdealDivisorSection_zero_iff (R.sheet a).ker R.algebraicOpen
    R.affineIntersection (R.frame a) R.analyticChart R.subordinate i q hq]
  exact hOff

theorem exceptionalSheetTransition_analyticAt_ne_zero (a : G) (i j : R.indices) (x : V)
    (hx : x ∈ ((c R i).symm.trans (c R j)).source) : AnalyticAt ℂ (R.exceptionalSheetTransition a i j) x ∧ R.exceptionalSheetTransition a i j x ≠ 0 :=
  normalizationAnalyticAffineLineTransition_isUnit R.algebraicOpen R.affineIntersection R.analyticChart
    R.subordinate (R.sectionTransitions a) i j x hx

end NormalizationExceptionalDivisorAtlas

namespace ExceptionalSheetBoundaryAtlas

open NormalizationExceptionalDivisorAtlas

variable {R : NormalizationExceptionalDivisorAtlas} {a : G} (F : ExceptionalSheetBoundaryAtlas R a)

/-- Multiplying the sheet equation by this unit gives the normal coordinate. -/
def normalSectionUnit (i : F.indices) (y : V) : ℂ :=
  (F.data i).factor y * ∏ b ∈ (Finset.univ : Finset G).erase a, (R.exceptionalSheetSection b).coefficient i.val y

theorem normalSectionUnit_analyticAt_ne_zero (i : F.indices) (y : V) (hy : y ∈ (c R i.val).target) :
    AnalyticAt ℂ (F.normalSectionUnit i) y ∧ F.normalSectionUnit i y ≠ 0 := by
  classical
  have h := (F.data i).factor_analyticAt_ne_zero y hy
  refine ⟨h.1.mul (((Finset.univ : Finset G).erase a).analyticAt_fun_prod
    (fun b _ => (R.exceptionalSheetSection b).analyticAt i.val y hy)), mul_ne_zero h.2 (Finset.prod_ne_zero_iff.mpr (fun b hb => ?_))⟩
  let q := (c R i.val).symm y
  have hq : q ∈ (c R i.val).source := (c R i.val).map_target hy
  have hne : b ≠ (F.data i).sheet := by
    rw [F.label i]
    exact (Finset.mem_erase.mp hb).1
  have hOff := (F.data i).avoidOtherSheets q hq b hne
  have hC := R.exceptionalSheetSection_ne_zero b i.val q hq hOff
  rwa [(c R i.val).right_inv hy] at hC

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
theorem section_mul_normalSectionUnit (i : F.indices) (y : V) (hy : y ∈ (c R i.val).target) :
    (R.exceptionalSheetSection a).coefficient i.val y * F.normalSectionUnit i y = y (F.data i).index := by
  classical
  have h := (F.data i).boundaryPreimageSection_mul_factor y hy
  change ((∏ b : G, (R.exceptionalSheetSection b).coefficient i.val y) * (F.data i).factor y) = _ at h
  rw [← Finset.mul_prod_erase Finset.univ (fun b : G => (R.exceptionalSheetSection b).coefficient i.val y) (Finset.mem_univ a)] at h
  simpa only [normalSectionUnit, mul_assoc, mul_comm ((F.data i).factor y)] using h

private theorem section_ne_zero_off_charts
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i)) (i : R.indices) (hi : i ∉ F.indices)
    (q : M) (hq : q ∈ (c R i).source) : (R.exceptionalSheetSection a).coefficient i (c R i q) ≠ 0 := by
  apply R.exceptionalSheetSection_ne_zero a i q hq
  rcases hAdapted i with hOff | hN
  · exact fun h => hOff q hq ((R.projection_mem_rayZero_iff_exists_sheet (normalizationComplexPointSupport q)).mpr ⟨a, h⟩)
  · have hne : a ≠ (Classical.choice hN).sheet := fun h => hi ((F.indices_iff i).mpr ⟨hN, h.symm⟩)
    exact (Classical.choice hN).avoidOtherSheets q hq a hne

private theorem ambient_transition (i j : R.indices) (x : V)
    (hx : x ∈ ((c R i).symm.trans (c R j)).source) : AnalyticAt ℂ ((c R i).symm.trans (c R j)) x :=
  (R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2

private def sheetCurvatureForm : closedChartTwoForms (c R) (A R) :=
  chartHermitianLineMetricCurvature (c R) (A R) (R.exceptionalSheetTransition a) ambient_transition
    (fun i j x hx => (ambient_transition i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (R.exceptionalSheetTransition_analyticAt_ne_zero a i j x hx).1) (fun i j x hx => (R.exceptionalSheetTransition_analyticAt_ne_zero a i j x hx).2) (R.exceptionalSheetMetric a)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The triple product with one exceptional divisor restricts to the
mixed surface pairing on its own sheet. -/
theorem mixedCurvaturePairing_single_exceptional
    (k : Fin 3) (v : Module.Basis (Fin 4) ℝ X)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i)) (C H : AtlasDeRhamTwo (c R) (A R)) :
    R.adaptedMixedCurvaturePairing (rayZeroNormalRealBasis k v) C (R.curvatureClass a) H =
      F.surfacePairing v (F.restrictDeRhamTwo C) (F.restrictDeRhamTwo H) * (-4 * Real.pi) := by
  refine Quotient.inductionOn C fun d => Quotient.inductionOn H fun e => ?_
  let β := closedChartTwoForms_mixedWedge d e
  let b := rayZeroNormalRealBasis k v
  have hIntegral := R.sectionRestrictionIntegral_eq β (R.exceptionalSheetMetric a) (R.exceptionalSheetSection a)
    (fun i j x hx => (R.exceptionalSheetTransition_analyticAt_ne_zero a i j x hx).1) (fun i j x hx => (R.exceptionalSheetTransition_analyticAt_ne_zero a i j x hx).2)
    b v F.indices F.data F.normalSectionUnit F.normalSectionUnit_analyticAt_ne_zero
    F.section_mul_normalSectionUnit (F.section_ne_zero_off_charts hAdapted) (closedChartTwoForms_mixedWedge_closed d e)
  change R.adaptedMixedCurvaturePairing b (Submodule.Quotient.mk d) (Submodule.Quotient.mk (sheetCurvatureForm (R := R) (a := a)))
    (Submodule.Quotient.mk e) = _
  rw [R.adaptedMixedCurvaturePairing_swap_first]
  unfold NormalizationExceptionalDivisorAtlas.adaptedMixedCurvaturePairing
  rw [atlasDeRhamTwoMixedCurvaturePairing_mk]
  change (∑ i, ∫ y in (c R i).target, R.weight i ((c R i).symm y) * coordinateWedgeTwo
    (hermitianLineCurvature ((R.exceptionalSheetMetric a).density i) y) (β.val i y) b) = _
  have hS (W : V [⋀^Fin 2]→L[ℝ] ℝ) (T : V [⋀^Fin 4]→L[ℝ] ℝ) (t : ℝ) :
      coordinateWedgeTwo W (t • T) = t • coordinateWedgeTwo W T := (coordinateWedgeTwoLinearRight W).map_smul t T
  change (∑ i, ∫ y in (c R i).target, coordinateWedgeTwo (hermitianLineCurvature ((R.exceptionalSheetMetric a).density i) y)
    (R.weight i ((c R i).symm y) • β.val i y) b) = _ at hIntegral
  simp only [hS, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hIntegral
  rw [hIntegral]
  apply congrArg (fun t : ℝ => t * (-4 * Real.pi))
  refine Eq.trans ?_ (F.boundaryIntegral_mixedWedge v d e)
  unfold boundaryIntegral
  apply Finset.sum_congr rfl
  intro i _
  exact F.local_boundaryIntegral_eq β k v i

end ExceptionalSheetBoundaryAtlas

end

end Uniruledness.AbelianCover
