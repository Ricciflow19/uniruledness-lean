import Uniruledness.AbelianCover.HolomorphicLinearChartSectionRestriction
import Uniruledness.AbelianCover.NormalizationExceptionalAdaptedRayCurvature

/-!
# Restrictions of individual exceptional divisor curvature classes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev G := ULift CoverCharacter
private abbrev X := Fin 2 → ℂ
private abbrev V := Fin 3 → ℂ
private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart

namespace ExceptionalSheetBoundaryAtlas

variable {R : NormalizationExceptionalDivisorAtlas} {a : G} (F : ExceptionalSheetBoundaryAtlas R a)

private theorem ambient_transition (i j : R.indices) (x : V)
    (hx : x ∈ ((c R i).symm.trans (c R j)).source) : AnalyticAt ℂ ((c R i).symm.trans (c R j)) x :=
  (R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2

set_option maxRecDepth 3072 in
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A different exceptional line restricts trivially to the given sheet,
since its canonical section never vanishes there. -/
theorem restrictDeRhamTwo_curvatureClass_of_ne {b : G} (hb : b ≠ a) :
    F.restrictDeRhamTwo (R.curvatureClass b) = 0 := by
  let : DecidableEq R.indices := Classical.decEq _
  let D := (R.sheet b).ker
  let E := R.frame b
  let t := schemeLineFrameTransitions (closedSubschemeIdealModule D) R.algebraicOpen E ℂ (p ≫ toricStructureMap ℂ)
  let hG := normalizationAnalyticAffineLineTransition_isUnit R.algebraicOpen R.affineIntersection R.analyticChart R.subordinate t
  let m := normalizationAnalyticIdealDivisorMetric R.algebraicOpen R.affineIntersection R.analyticChart
    R.subordinate R.weight R.weight_nonneg R.weight_sum R.weight_support R.weight_smooth D E
  let s := normalizationAnalyticIdealDivisorSection D R.algebraicOpen R.affineIntersection E R.analyticChart R.subordinate
  let f (q : toricRayZeroComplexPoints) := ((R.sheetHomeomorph a).symm q).val
  exact linearChartRestrictionDeRhamTwo_curvature_eq_zero_of_section (f := f) Subtype.val F.tangentInclusion
    F.tangentInclusion_in_chart ambient_transition F.transition_analyticAt
    (fun i j x hx => (hG i j x hx).1) (fun i j x hx => (hG i j x hx).2) m s (fun i x hx => by
      let q := (F.data i).restrictionChart.symm x
      let u := (R.sheetHomeomorph a).symm q
      have hT := F.tangentInclusion_in_chart i x hx
      have hu : u.val ∈ (c R i.val).source := hT.2.symm ▸ (c R i.val).map_target hT.1
      have hCoord : c R i.val u.val = F.tangentInclusion i x := by
        exact (congrArg (c R i.val) hT.2).trans ((c R i.val).right_inv hT.1)
      rw [← hCoord, ne_eq, normalizationAnalyticIdealDivisorSection_zero_iff D R.algebraicOpen
        R.affineIntersection E R.analyticChart R.subordinate i.val u.val hu]
      exact fun h => (Set.disjoint_left.mp (R.disjointSupport hb)) h u.property)

/-- On its own sheet each exceptional divisor restricts to its normal line. -/
theorem restrictDeRhamTwo_curvatureClass_self
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i)) :
    F.restrictDeRhamTwo (R.curvatureClass a) =
      (-2 : ℤ) • F.boundaryDeRhamTwo (liftCoordinates ⟨1, 0, 0⟩) := by
  classical
  have h := F.restrictDeRhamTwo_boundaryPreimageCurvatureClass_normal hAdapted
  rw [R.boundaryPreimageCurvatureClass_eq_sum, _root_.map_sum] at h
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
    (fun b _ hb => F.restrictDeRhamTwo_curvatureClass_of_ne hb)] at h
  exact h

end ExceptionalSheetBoundaryAtlas

end

end Uniruledness.AbelianCover
