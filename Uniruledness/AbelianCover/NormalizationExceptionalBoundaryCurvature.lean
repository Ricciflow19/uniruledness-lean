import Uniruledness.AbelianCover.HolomorphicLinearChartCurvatureRestriction
import Uniruledness.AbelianCover.NormalizationExceptionalAmbientToricMetric
import Uniruledness.AbelianCover.NormalizationExceptionalBoundaryFormRestriction
import Uniruledness.AbelianCover.ToricRayZeroDivisorCurvature

/-!
# Comparing a toric pullback curvature on a sheet with the boundary curvature
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set Uniruledness.AppendixA
open scoped Manifold

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev G := ULift CoverCharacter
private abbrev B := toricRayZeroComplexPoints
private abbrev X := Fin 2 → ℂ
private abbrev V := Fin 3 → ℂ

local instance : ChartedSpace X B := toricRayZeroComplexChartedSpace

namespace ExceptionalSheetBoundaryAtlas

variable {R : NormalizationExceptionalDivisorAtlas} {a : G} (F : ExceptionalSheetBoundaryAtlas R a)

private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart
private abbrev d (i : F.indices) := (F.data i).restrictionChart
private abbrev b (q : B) := chartAt X q

private theorem ambient_transition (i j : R.indices) (x : V)
    (hx : x ∈ ((c R i).symm.trans (c R j)).source) : AnalyticAt ℂ ((c R i).symm.trans (c R j)) x :=
  (R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2

/-- Restriction to one exceptional sheet in degree-two real de Rham cohomology. -/
def restrictDeRhamTwo : AtlasDeRhamTwo (c R) (holomorphicAtlasDerivative (c R)) →ₗ[ℝ]
    AtlasDeRhamTwo (d F) (holomorphicAtlasDerivative (d F)) :=
  linearChartRestrictionDeRhamTwo (f := fun q => ((R.sheetHomeomorph a).symm q).val)
    Subtype.val F.tangentInclusion F.tangentInclusion_in_chart ambient_transition F.transition_analyticAt

/-- Toric affine coordinates underlying a restricted sheet chart. -/
def sheetVertexData (i : F.indices) : ToricVertexChartData (d F i) (Subtype.val : B → toricComplexPoints) where
  vertex := (F.data i).vertex
  coordinates := F.tangentInclusion i
  coordinates_analyticAt x _ := (F.tangentInclusion i).analyticAt x
  projects x hx := ((F.data i).vertexProjection _ (F.tangentInclusion_in_chart i x hx).1).symm.trans
    ((F.data i).restrictionChart_symm_projection x hx).symm

private def ordinaryVertexData (q : B) : ToricVertexChartData (b q) (Subtype.val : B → toricComplexPoints) where
  vertex := (toricRayZeroChartIndexAt q).val.1
  coordinates := toricRayZeroChartAffineCoordinates q
  coordinates_analyticAt x _ := by
    let L := (rayZeroNormalProductEquiv (toricRayZeroChartIndexAt q).val.2).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℂ X ℂ)
    exact L.analyticAt x
  projects x _ := toricRayZeroChartAffineCoordinates_vertexMap q x

private def combinedChart : F.indices ⊕ B → OpenPartialHomeomorph B X := Sum.elim (d F) b

private def combinedVertexData (i : F.indices ⊕ B) :
    ToricVertexChartData (F.combinedChart i) (Subtype.val : B → toricComplexPoints) :=
  match i with
  | .inl j => F.sheetVertexData j
  | .inr q => ordinaryVertexData q

private theorem boundary_cover (q : B) : q ∈ (b q).source := mem_chart_source X q

private theorem transition_to_boundary (i : F.indices) (q : B) (x : X)
    (hx : x ∈ ((d F i).symm.trans (b q)).source) : AnalyticAt ℂ ((d F i).symm.trans (b q)) x :=
  toricRayZeroTangentChart_transition_analyticAt _ _ _ _ (F.data i).facet_eq
    (toricRayZeroChartIndexAt q).property x ⟨hx.1.1, hx.2⟩

/-- The reference boundary metric expressed on the projected sheet. -/
def boundaryMetric (D : InvariantDivisor) :
    ChartHermitianLineMetric (d F) (ToricVertexChartData.transition F.sheetVertexData D) := by
  let m : ChartHermitianLineMetric (fun q => F.combinedChart (.inr q))
      (fun i j => ToricVertexChartData.transition F.combinedVertexData D (.inr i) (.inr j)) :=
    toricRayZeroDivisorReferenceMetric D
  exact m.reframeAtlas (s := id) boundary_cover
    (ToricVertexChartData.transition_analyticAt_ne_zero F.combinedVertexData D)
    (ToricVertexChartData.transition_cocycle F.combinedVertexData D) F.transition_to_boundary

/-- The ordinary boundary curvature class expressed in the projected sheets' charts. -/
def boundaryDeRhamTwo (D : InvariantDivisor) : AtlasDeRhamTwo (d F) (holomorphicAtlasDerivative (d F)) :=
  atlasDeRhamTwo_change F.transition_analyticAt toricRayZeroChartAt_transition_analyticAt
    F.transition_to_boundary boundary_cover (toricRayZeroDivisorCurvatureClass D)

set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reference metric on a sheet represents the ordinary boundary class. -/
theorem boundaryDeRhamTwo_eq_curvature (D : InvariantDivisor) :
    F.boundaryDeRhamTwo D = Submodule.Quotient.mk (chartHermitianLineMetricCurvature (d F)
      (holomorphicAtlasDerivative (d F)) (ToricVertexChartData.transition F.sheetVertexData D)
      F.transition_analyticAt (fun i j x hx => (F.transition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
      (fun i j x hx => (ToricVertexChartData.transition_analyticAt_ne_zero F.sheetVertexData D i j x hx).1)
      (fun i j x hx => (ToricVertexChartData.transition_analyticAt_ne_zero F.sheetVertexData D i j x hx).2)
      (F.boundaryMetric D)) := by
  let h := ToricVertexChartData.transition_analyticAt_ne_zero F.combinedVertexData D
  let m : ChartHermitianLineMetric (fun q => F.combinedChart (.inr q))
      (fun i j => ToricVertexChartData.transition F.combinedVertexData D (.inr i) (.inr j)) :=
    toricRayZeroDivisorReferenceMetric D
  exact chartHermitianLineMetric_curvatureClass_changeAtlas F.transition_analyticAt
    toricRayZeroChartAt_transition_analyticAt F.transition_to_boundary boundary_cover
    (fun i j x hx => (h (.inl i) (.inl j) x hx).1) (fun i j x hx => (h (.inl i) (.inl j) x hx).2)
    (fun i j x hx => (h (.inr i) (.inr j) x hx).1) (fun i j x hx => (h (.inr i) (.inr j) x hx).2)
    (fun i j x hx => (h (.inl i) (.inr j) x hx).1) (fun i j x hx => (h (.inl i) (.inr j) x hx).2)
    (F.boundaryMetric D) m
    (m.reframeAtlas_density boundary_cover h
      (ToricVertexChartData.transition_cocycle F.combinedVertexData D) F.transition_to_boundary)

private theorem vertexData_eq_of_sheet (i : F.indices) :
    (R.toricVertexChartData i.val).vertex = (F.data i).vertex ∧
      (R.toricVertexChartData i.val).coordinates = id := by
  have h := R.toricVertexChartData_eq_of_normal ⟨F.data i⟩
  exact ⟨h.1.trans (congrArg NormalizationRayZeroFrameData.vertex (F.data_is_chosen i).symm), h.2⟩

private theorem transition_restriction (D : InvariantDivisor) (i j : F.indices) (x : X) :
    ToricVertexChartData.transition R.toricVertexChartData D i.val j.val (F.tangentInclusion i x) =
      ToricVertexChartData.transition F.sheetVertexData D i j x := by
  unfold ToricVertexChartData.transition
  rw [(F.vertexData_eq_of_sheet i).1, (F.vertexData_eq_of_sheet j).1, (F.vertexData_eq_of_sheet i).2]
  rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An ambient toric pullback class restricts to the same class as the
ordinary toric divisor on the boundary, on every exceptional sheet. -/
theorem restrictDeRhamTwo_adaptedToricDivisorCurvatureClass (D : InvariantDivisor) :
    F.restrictDeRhamTwo (R.adaptedToricDivisorCurvatureClass D) = F.boundaryDeRhamTwo D := by
  let h := ToricVertexChartData.transition_analyticAt_ne_zero R.toricVertexChartData D
  let m := R.toricDivisorMetric D
  let f (q : B) := ((R.sheetHomeomorph a).symm q).val
  let H := lineTransition_linearChartRestriction (f := f) Subtype.val F.tangentInclusion F.tangentInclusion_in_chart
    (fun i j x hx => (h i j x hx).1) (fun i j x hx => (h i j x hx).2)
  have hRestrict := linearChartRestrictionDeRhamTwo_curvature (f := f) Subtype.val F.tangentInclusion
    F.tangentInclusion_in_chart ambient_transition F.transition_analyticAt
    (fun i j x hx => (h i j x hx).1) (fun i j x hx => (h i j x hx).2) m
  refine hRestrict.trans ((chartHermitianLineMetric_curvatureClass_eq_of_changeFrame (f := fun _ _ => 1)
    (holomorphicAtlasDerivative (d F)) F.transition_analyticAt
    (fun i j x hx => (F.transition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (H i j x hx).1) (fun i j x hx => (H i j x hx).2)
    (fun i j x hx => (ToricVertexChartData.transition_analyticAt_ne_zero F.sheetVertexData D i j x hx).1)
    (fun i j x hx => (ToricVertexChartData.transition_analyticAt_ne_zero F.sheetVertexData D i j x hx).2)
    (fun _ _ _ => analyticAt_const) (fun _ _ _ => one_ne_zero)
    (fun i j q _ _ => by simp only [mul_one, one_mul]; exact F.transition_restriction D i j (d F i q))
    (m.linearChartRestriction (f := f) Subtype.val F.tangentInclusion F.tangentInclusion_in_chart) (F.boundaryMetric D)).symm.trans
    (F.boundaryDeRhamTwo_eq_curvature D).symm)

/-- The pulled-back branch line has zero curvature class on every exceptional sheet. -/
theorem restrictDeRhamTwo_adaptedToricDivisorCurvatureClass_branch :
    F.restrictDeRhamTwo (R.adaptedToricDivisorCurvatureClass (boundaryDivisor 5)) = 0 := by
  rw [F.restrictDeRhamTwo_adaptedToricDivisorCurvatureClass, boundaryDeRhamTwo,
    toricRayZeroDivisorCurvatureClass_branch, map_zero]

/-- The toric line representing the canonical cube restricts to the
curvature class of minus three times P on every exceptional sheet. -/
theorem restrictDeRhamTwo_adaptedToricDivisorCurvatureClass_canonicalCube :
    F.restrictDeRhamTwo (R.adaptedToricDivisorCurvatureClass canonicalCubeBaseDivisor) =
      (-3 : ℤ) • F.boundaryDeRhamTwo (liftCoordinates ⟨1, 0, 0⟩) := by
  rw [F.restrictDeRhamTwo_adaptedToricDivisorCurvatureClass, boundaryDeRhamTwo,
    toricRayZeroDivisorCurvatureClass_canonicalCube, map_zsmul]
  rfl

/-- The actual canonical cube curvature class on each exceptional sheet
is the restricted toric class (-3P). -/
theorem restrictDeRhamTwo_canonicalCube :
    F.restrictDeRhamTwo (normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover
      normalizationCanonicalCubeCurvatureClass) = (-3 : ℤ) • F.boundaryDeRhamTwo (liftCoordinates ⟨1, 0, 0⟩) := by
  rw [← R.adaptedToricDivisorCurvatureClass_canonicalCube]
  exact F.restrictDeRhamTwo_adaptedToricDivisorCurvatureClass_canonicalCube

end ExceptionalSheetBoundaryAtlas

end

end Uniruledness.AbelianCover
