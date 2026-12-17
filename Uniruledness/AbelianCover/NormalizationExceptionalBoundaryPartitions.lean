import Uniruledness.AbelianCover.NormalizationExceptionalBoundaryRestrictionCharts

/-!
# Smooth partitions on the individual projected exceptional sheets
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set Uniruledness.AppendixA
open scoped BigOperators ContDiff

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev G := ULift CoverCharacter
private abbrev B := toricRayZeroComplexPoints
private abbrev X := Fin 2 → ℂ
private abbrev V := Fin 3 → ℂ

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

/-- The given sheet projected onto the ordinary toric boundary. -/
def sheetHomeomorph (a : G) : normalizationExceptionalSheetComplexPoints (R.sheet a) ≃ₜ B := by
  letI : IsClosedImmersion (R.sheet a) := R.closed a
  exact normalizationExceptionalSheetComplexHomeomorph (R.sheet a) (R.overBoundary a)

/-- The ambient partition function restricted to the sheet and
transported to the toric boundary. -/
def boundarySheetWeight (a : G) (i : R.indices) (q : B) : ℝ :=
  R.weight i ((R.sheetHomeomorph a).symm q).val

end NormalizationExceptionalDivisorAtlas

/-- A finite collection of actual normal charts on one exceptional
sheet, with its induced smooth partition on the toric boundary. -/
structure ExceptionalSheetBoundaryAtlas (R : NormalizationExceptionalDivisorAtlas) (a : G) where
  indices : Finset R.indices
  data : ∀ i : indices, NormalizationRayZeroFrameData R i.val
  label : ∀ i : indices, (data i).sheet = a
  indices_iff : ∀ i : R.indices, i ∈ indices ↔
    ∃ h : Nonempty (NormalizationRayZeroFrameData R i), (Classical.choice h).sheet = a
  data_is_chosen : ∀ i : indices, data i = Classical.choice ⟨data i⟩
  cover : ∀ q : B, ∃ i : indices, q ∈ (data i).restrictionChart.source
  weight_sum : ∀ q : B, ∑ i : indices, R.boundarySheetWeight a i.val q = 1
  weight_support : ∀ i : indices, tsupport (R.boundarySheetWeight a i.val) ⊆ (data i).restrictionChart.source
  weight_smooth : ∀ i j : indices,
    ContDiffOn ℝ ∞ (fun x => R.boundarySheetWeight a j.val ((data i).restrictionChart.symm x))
      (data i).restrictionChart.target

namespace NormalizationRayZeroFrameData

variable {R : NormalizationExceptionalDivisorAtlas} {i : R.indices} (D : NormalizationRayZeroFrameData R i)

/-- The unrestricted inverse of the projected boundary map agrees
with the inverse map on its labelled sheet. -/
theorem sheetProjection_symm_val_eq {a : G} (ha : D.sheet = a) (q : B) :
    (D.sheetProjection.symm q).val = ((R.sheetHomeomorph a).symm q).val := by
  subst a
  rfl

end NormalizationRayZeroFrameData

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A finite adapted ambient atlas induces a smooth partition of
unity on each of its complex exceptional sheets. -/
theorem exceptionalSheetBoundaryAtlas_nonempty
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (R.analyticChart i).chart.source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i))
    (a : G) : Nonempty (ExceptionalSheetBoundaryAtlas R a) := by
  classical
  let J : Finset R.indices := Finset.univ.filter
    (fun i => ∃ h : Nonempty (NormalizationRayZeroFrameData R i), (Classical.choice h).sheet = a)
  have hData (i : J) : ∃ h : Nonempty (NormalizationRayZeroFrameData R i.val), (Classical.choice h).sheet = a :=
    (Finset.mem_filter.mp i.property).2
  let D (i : J) := Classical.choice (hData i).choose
  have hLabel (i : J) : (D i).sheet = a := (hData i).choose_spec
  have hIndex (i : R.indices) : i ∈ J ↔
      ∃ h : Nonempty (NormalizationRayZeroFrameData R i), (Classical.choice h).sheet = a := by
    simp [J]
  let e := R.sheetHomeomorph a
  have hAssign (q : normalizationExceptionalSheetComplexPoints (R.sheet a)) (i : R.indices)
      (hq : q.val ∈ (R.analyticChart i).chart.source) : i ∈ J := by
    have hBase := (R.projection_mem_rayZero_iff_exists_sheet (normalizationComplexPointSupport q.val)).mpr
      ⟨a, q.property⟩
    rcases hAdapted i with hOff | hN
    · exact (hOff q.val hq hBase).elim
    · let N := Classical.choice hN
      have hEq : N.sheet = a := by
        by_contra h
        exact N.avoidOtherSheets q.val hq a (Ne.symm h) q.property
      exact (hIndex i).mpr ⟨hN, hEq⟩
  refine ⟨⟨J, D, hLabel, hIndex, (fun _ => rfl), ?_, ?_, ?_, ?_⟩⟩
  · intro q
    obtain ⟨i, hi⟩ := R.cover (e.symm q).val
    let j : J := ⟨i, hAssign (e.symm q) i hi⟩
    refine ⟨j, ?_⟩
    rw [(D j).restrictionChart_source]
    change ((D j).sheetProjection.symm q).val ∈ (R.analyticChart j.val).chart.source
    rwa [(D j).sheetProjection_symm_val_eq (hLabel j)]
  · intro q
    have hGone (i : R.indices) (hi : i ∉ J) : R.weight i (e.symm q).val = 0 := by
      by_contra h
      apply hi
      exact hAssign (e.symm q) i (R.weight_support i (subset_tsupport (R.weight i) h))
    change (∑ i : J, R.weight i.val (e.symm q).val) = 1
    exact (Finset.sum_coe_sort J (fun i : R.indices => R.weight i (e.symm q).val)).trans
      ((Finset.sum_subset (Finset.subset_univ J) (fun i _ hi => hGone i hi)).trans (R.weight_sum (e.symm q).val))
  · intro i q hq
    have hCont : Continuous (fun q : B => (e.symm q).val) :=
      continuous_subtype_val.comp e.symm.continuous
    have hSub : Function.support (R.boundarySheetWeight a i.val) ⊆
        (fun q : B => (e.symm q).val) ⁻¹' tsupport (R.weight i.val) :=
      fun y hy => subset_tsupport (R.weight i.val) hy
    have hClosed : IsClosed ((fun q : B => (e.symm q).val) ⁻¹' tsupport (R.weight i.val)) :=
      isClosed_closure.preimage hCont
    have hQ := R.weight_support i.val (closure_minimal hSub hClosed hq)
    rw [(D i).restrictionChart_source]
    change ((D i).sheetProjection.symm q).val ∈ (R.analyticChart i.val).chart.source
    rwa [(D i).sheetProjection_symm_val_eq (hLabel i)]
  · intro i j
    let k := (D i).index
    let E := rayZeroNormalProductEquiv k
    let L := E.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ X ℂ)
    let C := (R.analyticChart i.val).chart
    have hL : ContDiff ℝ ∞ (L : X → V) := (L.restrictScalars ℝ).contDiff
    have hX (x : X) (hx : x ∈ (D i).restrictionChart.target) : L x ∈ C.target := by
      rw [(D i).restrictionChart_target] at hx
      exact hx
    have hComp := (R.weight_smooth i.val j.val).comp hL.contDiffOn hX
    apply hComp.congr
    intro x hx
    change R.weight j.val (e.symm ((D i).restrictionChart.symm x)).val =
      R.weight j.val (C.symm (L x))
    rw [← (D i).sheetProjection_symm_val_eq (hLabel i), (D i).restrictionChart_symm_lift x hx]
    rfl

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
