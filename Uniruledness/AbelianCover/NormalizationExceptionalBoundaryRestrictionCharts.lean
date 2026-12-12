import Uniruledness.AbelianCover.NormalizationExceptionalComplexBoundary
import Uniruledness.AbelianCover.NormalizationExceptionalDivisorRestrictionIntegral

/-!
# Restriction of the finite exceptional atlas to the toric boundary
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set Uniruledness.AppendixA

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev X := Fin 2 → ℂ
private abbrev V := Fin 3 → ℂ
private abbrev B := toricRayZeroComplexPoints

namespace NormalizationRayZeroFrameData

variable {R : NormalizationExceptionalDivisorAtlas} {i : R.indices} (D : NormalizationRayZeroFrameData R i)

private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart
private abbrev e := rayZeroNormalProductEquiv D.index
private abbrev A := normalizationRayZeroProductChart (R.analyticChart i) D.index
private abbrev T := toricRayZeroTangentChart D.vertex D.index D.facet_eq
private abbrev S := normalizationExceptionalSheetComplexPoints (R.sheet D.sheet)

local instance : IsClosedImmersion (R.sheet D.sheet) := R.closed D.sheet

/-- The chosen exceptional sheet's projection to the toric boundary. -/
def sheetProjection : S D ≃ₜ B :=
  normalizationExceptionalSheetComplexHomeomorph (R.sheet D.sheet) (R.overBoundary D.sheet)

/-- The boundary chart obtained by restricting the ambient chart to its sheet. -/
def restrictionChart : OpenPartialHomeomorph B X :=
  (T D).restrOpen {q : B | ((D.sheetProjection).symm q).val ∈ (c R i).source}
    ((c R i).open_source.preimage (continuous_subtype_val.comp D.sheetProjection.symm.continuous))

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem sheetProjection_coordinates (q : S D) (hq : q.val ∈ (c R i).source) :
    D.sheetProjection q ∈ (T D).source ∧
      T D (D.sheetProjection q) = (e D ((c R i) q.val)).1 :=
  normalizationExceptionalSheet_tangentCoordinates (R.sheet D.sheet) (R.overBoundary D.sheet)
    D.vertex D.index D.facet_eq (R.analyticChart i) D.vertexProjection q hq

/-- The restricted chart covers the projected portion of the chosen sheet. -/
theorem restrictionChart_source :
    D.restrictionChart.source = {q : B | (D.sheetProjection.symm q).val ∈ (c R i).source} := by
  ext q
  constructor
  · exact fun h => h.2
  · intro h
    have hT := (D.sheetProjection_coordinates (D.sheetProjection.symm q) h).1
    rw [D.sheetProjection.apply_symm_apply] at hT
    exact ⟨hT, h⟩

private theorem normalCoordinate_of_sheet (q : S D) (hq : q.val ∈ (c R i).source) :
    (e D ((c R i) q.val)).2 = 0 := by
  have hP := D.vertexProjection ((c R i) q.val) ((c R i).map_source hq)
  rw [(c R i).left_inv hq] at hP
  have hK := (R.projection_mem_rayZero_iff_exists_sheet (normalizationComplexPointSupport q.val)).mpr ⟨D.sheet, q.property⟩
  rw [← toricComplexPointSupport_normalizationProjection, hP] at hK
  exact (toricComplexVertexMap_rayZero_iff D.vertex D.index D.facet_eq _).mp hK

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The target of the restricted boundary chart is precisely the
zero section in the target of the ambient product chart. -/
theorem restrictionChart_target :
    D.restrictionChart.target = {x : X | (x, 0) ∈ (A D).target} := by
  ext x
  constructor
  · intro hx
    let q := D.restrictionChart.symm x
    let u := D.sheetProjection.symm q
    have hq : q ∈ D.restrictionChart.source := D.restrictionChart.map_target hx
    have hu : u.val ∈ (c R i).source := by
      rw [D.restrictionChart_source] at hq
      exact hq
    have hZero := D.normalCoordinate_of_sheet u hu
    have hX : (e D ((c R i) u.val)).1 = x := by
      rw [← (D.sheetProjection_coordinates u hu).2, show D.sheetProjection u = q from D.sheetProjection.apply_symm_apply q]
      exact D.restrictionChart.right_inv hx
    have h : e D ((c R i) u.val) = (x, 0) := Prod.ext hX hZero
    change (e D).symm (x, 0) ∈ (c R i).target
    rw [← h, ContinuousLinearEquiv.symm_apply_apply]
    exact (c R i).map_source hu
  · intro hx
    let y := (e D).symm (x, 0)
    let q := (c R i).symm y
    have hy : y ∈ (c R i).target := hx
    have hq : q ∈ (c R i).source := (c R i).map_target hy
    have hP := D.vertexProjection y hy
    have hBase : toricComplexPointSupport (normalizationComplexProjection q) ∈ rayBoundarySet ℂ 0 := by
      rw [hP, toricComplexVertexMap_rayZero_iff D.vertex D.index D.facet_eq]
      exact rayZeroNormalProductEquiv_symm_apply_normal D.index (x, 0)
    rw [toricComplexPointSupport_normalizationProjection] at hBase
    obtain ⟨a, ha⟩ := (R.projection_mem_rayZero_iff_exists_sheet (normalizationComplexPointSupport q)).mp hBase
    have hEq : a = D.sheet := by
      by_contra h
      exact D.avoidOtherSheets q hq a h ha
    let u : S D := ⟨q, hEq ▸ ha⟩
    let t := D.sheetProjection u
    have ht : t ∈ D.restrictionChart.source := by
      rw [D.restrictionChart_source]
      change (D.sheetProjection.symm (D.sheetProjection u)).val ∈ (c R i).source
      rwa [D.sheetProjection.symm_apply_apply]
    have hX : D.restrictionChart t = x := by
      change T D (D.sheetProjection u) = x
      rw [(D.sheetProjection_coordinates u hq).2]
      change (e D ((c R i) ((c R i).symm y))).1 = x
      rw [(c R i).right_inv hy, show e D y = (x, 0) from (e D).apply_symm_apply (x, 0)]
    rw [← hX]
    exact D.restrictionChart.map_source ht

/-- The inverse restricted chart lifts to the ambient product chart
along its zero section. -/
theorem restrictionChart_symm_lift (x : X) (hx : x ∈ D.restrictionChart.target) :
    (D.sheetProjection.symm (D.restrictionChart.symm x)).val =
      (c R i).symm ((e D).symm (x, 0)) := by
  let q := D.restrictionChart.symm x
  let u := D.sheetProjection.symm q
  have hq : q ∈ D.restrictionChart.source := D.restrictionChart.map_target hx
  have hu : u.val ∈ (c R i).source := by
    rw [D.restrictionChart_source] at hq
    exact hq
  have hY : (e D ((c R i) u.val)).1 = x := by
    rw [← (D.sheetProjection_coordinates u hu).2, show D.sheetProjection u = q from D.sheetProjection.apply_symm_apply q]
    exact D.restrictionChart.right_inv hx
  have h : e D ((c R i) u.val) = (x, 0) := Prod.ext hY (D.normalCoordinate_of_sheet u hu)
  have hV : (c R i).symm ((e D).symm (x, 0)) = u.val := by
    rw [← h, ContinuousLinearEquiv.symm_apply_apply, (c R i).left_inv hu]
  exact hV.symm


/-- The inverse restricted chart is the toric projection of the
ambient product chart along its zero section. -/
theorem restrictionChart_symm_projection (x : X) (hx : x ∈ D.restrictionChart.target) :
    (D.restrictionChart.symm x).val =
      normalizationComplexProjection ((c R i).symm ((e D).symm (x, 0))) := by
  let q := D.restrictionChart.symm x
  have h := D.sheetProjection.apply_symm_apply q
  calc
    q.val = (D.sheetProjection (D.sheetProjection.symm q)).val := (congrArg Subtype.val h).symm
    _ = normalizationComplexProjection (D.sheetProjection.symm q).val := rfl
    _ = _ := congrArg normalizationComplexProjection (D.restrictionChart_symm_lift x hx)

end NormalizationRayZeroFrameData

end

end Uniruledness.AbelianCover
