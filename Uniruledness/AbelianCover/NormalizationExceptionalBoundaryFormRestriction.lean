import Uniruledness.AbelianCover.HolomorphicLinearChartRestriction
import Uniruledness.AbelianCover.NormalizationExceptionalBoundaryPartitions

/-!
# Smooth real forms restricted from the normalization to a projected sheet
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set Uniruledness.AppendixA

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev G := ULift CoverCharacter
private abbrev X := Fin 2 → ℂ
private abbrev V := Fin 3 → ℂ

namespace ExceptionalSheetBoundaryAtlas

variable {R : NormalizationExceptionalDivisorAtlas} {a : G} (F : ExceptionalSheetBoundaryAtlas R a)

private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart
private abbrev d (i : F.indices) := (F.data i).restrictionChart

/-- The ambient affine coordinates of the zero section of a normal
chart, as a complex-linear inclusion. -/
def tangentInclusion (i : F.indices) : X →L[ℂ] V :=
  (rayZeroNormalProductEquiv (F.data i).index).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ X ℂ)

theorem tangentInclusion_in_chart (i : F.indices) (x : X) (hx : x ∈ (d F i).target) :
    F.tangentInclusion i x ∈ (c R i.val).target ∧
      ((R.sheetHomeomorph a).symm ((d F i).symm x)).val =
        (c R i.val).symm (F.tangentInclusion i x) := by
  refine ⟨?_, ?_⟩
  · rw [(F.data i).restrictionChart_target] at hx
    exact hx
  · rw [← (F.data i).sheetProjection_symm_val_eq (F.label i), (F.data i).restrictionChart_symm_lift x hx]
    rfl

theorem transition_analyticAt (i j : F.indices) (x : X)
    (hx : x ∈ ((d F i).symm.trans (d F j)).source) :
    AnalyticAt ℂ ((d F i).symm.trans (d F j)) x := by
  exact toricRayZeroTangentChart_transition_analyticAt _ _ _ _
    (F.data i).facet_eq (F.data j).facet_eq x ⟨hx.1.1, hx.2.1⟩

private theorem ambient_transition_analyticAt (i j : R.indices) (y : V)
    (hy : y ∈ ((c R i).symm.trans (c R j)).source) :
    AnalyticAt ℂ ((c R i).symm.trans (c R j)) y :=
  (R.analyticChart i).transition_analyticAt (R.analyticChart j) y hy.1 hy.2

/-- Pullback of ambient real forms to a single sheet, written in its
projected toric boundary charts. -/
def restrictForms (n : ℕ) :
    smoothCompatibleChartForms (c R) (holomorphicAtlasDerivative (c R)) n →ₗ[ℝ]
      smoothCompatibleChartForms (d F) (holomorphicAtlasDerivative (d F)) n :=
  linearChartRestrictionForms (f := fun q => ((R.sheetHomeomorph a).symm q).val) Subtype.val F.tangentInclusion F.tangentInclusion_in_chart
    ambient_transition_analyticAt F.transition_analyticAt n

/-- The restriction commutes with taking the exterior derivative in
the ambient and tangential coordinate descriptions. -/
theorem restrictForms_extDeriv {n : ℕ}
    (β : smoothCompatibleChartForms (c R) (holomorphicAtlasDerivative (c R)) n)
    (i : F.indices) (x : X) (hx : x ∈ (d F i).target) :
    extDeriv ((F.restrictForms n β).val i) x =
      (extDeriv (β.val i.val) (F.tangentInclusion i x)).compContinuousLinearMap
        ((F.tangentInclusion i).restrictScalars ℝ) :=
  linearChartRestrictionForms_extDeriv (f := fun q => ((R.sheetHomeomorph a).symm q).val) Subtype.val F.tangentInclusion F.tangentInclusion_in_chart
    ambient_transition_analyticAt F.transition_analyticAt β i x hx

end ExceptionalSheetBoundaryAtlas

end

end Uniruledness.AbelianCover
