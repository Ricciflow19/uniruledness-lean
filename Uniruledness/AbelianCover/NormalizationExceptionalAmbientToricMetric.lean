import Uniruledness.AbelianCover.HermitianLineCurvatureAtlasChange
import Uniruledness.AbelianCover.HolomorphicLineMetricReframeAtlas
import Uniruledness.AbelianCover.NormalizationCanonicalCurvatureAtlasComparison
import Uniruledness.AbelianCover.NormalizationRayZeroLocalCurvature
import Uniruledness.AbelianCover.ToricVertexChartDivisorTransitions

/-!
# The ambient toric metric in the charts adapted to the exceptional divisor
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set Uniruledness.AppendixA
open scoped Manifold

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev M := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev C := normalizationCanonicalCorrectionChart
private abbrev d (q : M) := (C q).chart
private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart

private def chartVertexData (A : NormalizationComplexAnalyticChart) :
    ToricVertexChartData A.chart normalizationComplexProjection where
  vertex := A.baseIndex
  coordinates := normalizationChartVertexProjection A
  coordinates_analyticAt := normalizationChartVertexProjection_analyticAt A
  projects := normalizationChartVertexProjection_vertexMap A

private def correctionVertexData (q : M) : ToricVertexChartData (d q) normalizationComplexProjection where
  vertex := (C q).ambient.baseIndex
  coordinates := normalizationChartVertexProjection (C q).ambient
  coordinates_analyticAt x hx := normalizationChartVertexProjection_analyticAt (C q).ambient x
    ((C q).domain_subset ((C q).target_subset_domain hx))
  projects x hx := by
    rw [normalizationChartVertexProjection_vertexMap (C q).ambient x
      ((C q).domain_subset ((C q).target_subset_domain hx))]
    rfl

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

/-- The toric vertex data of an ambient chart. On a normal chart the
affine coordinates are exactly the ambient coordinates. -/
def toricVertexChartData (i : R.indices) : ToricVertexChartData (c R i) normalizationComplexProjection := by
  classical
  exact if h : Nonempty (NormalizationRayZeroFrameData R i) then
    let D := Classical.choice h
    ⟨D.vertex, id, fun x _ => analyticAt_id, fun x hx => (D.vertexProjection x hx).symm⟩
  else chartVertexData (R.analyticChart i)

theorem toricVertexChartData_eq_of_normal {i : R.indices} (h : Nonempty (NormalizationRayZeroFrameData R i)) :
    (R.toricVertexChartData i).vertex = (Classical.choice h).vertex ∧
      (R.toricVertexChartData i).coordinates = id := by
  rw [toricVertexChartData, dite_eq_left h]
  exact ⟨rfl, rfl⟩

private def combinedChart : R.indices ⊕ M → OpenPartialHomeomorph M V := Sum.elim (c R) d

private def combinedVertexData (i : R.indices ⊕ M) :
    ToricVertexChartData (R.combinedChart i) normalizationComplexProjection :=
  match i with
  | .inl j => R.toricVertexChartData j
  | .inr q => correctionVertexData q

private theorem correction_cover (q : M) : q ∈ (d q).source := by
  let := normalizationCanonicalCorrectionChartedSpace
  exact mem_chart_source V q

private theorem transition_to_correction (i : R.indices) (q : M) (x : V)
    (hx : x ∈ ((c R i).symm.trans (d q)).source) : AnalyticAt ℂ ((c R i).symm.trans (d q)) x :=
  (R.analyticChart i).transition_analyticAt (C q).ambient x hx.1 ((C q).source_subset_ambient hx.2)

/-- A toric divisor line metric in the finite adapted atlas, obtained from
the original pullback metric by holomorphic frame changes. -/
def toricDivisorMetric (D : InvariantDivisor) :
    ChartHermitianLineMetric (c R) (ToricVertexChartData.transition R.toricVertexChartData D) := by
  let m : ChartHermitianLineMetric (fun q => R.combinedChart (.inr q))
      (fun i j => ToricVertexChartData.transition R.combinedVertexData D (.inr i) (.inr j)) :=
    normalizationToricDivisorReferenceMetric D
  exact m.reframeAtlas (s := id) correction_cover
    (ToricVertexChartData.transition_analyticAt_ne_zero R.combinedVertexData D)
    (ToricVertexChartData.transition_cocycle R.combinedVertexData D) R.transition_to_correction

private theorem ambient_transition (i j : R.indices) (x : V)
    (hx : x ∈ ((c R i).symm.trans (c R j)).source) : AnalyticAt ℂ ((c R i).symm.trans (c R j)) x :=
  (R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2

/-- The real curvature class of the toric line in the finite adapted atlas. -/
def adaptedToricDivisorCurvatureClass (D : InvariantDivisor) :
    AtlasDeRhamTwo (c R) (holomorphicAtlasDerivative (c R)) :=
  Submodule.Quotient.mk (chartHermitianLineMetricCurvature (c R) (holomorphicAtlasDerivative (c R))
    (ToricVertexChartData.transition R.toricVertexChartData D) R.ambient_transition
    (fun i j x hx => (R.ambient_transition i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (ToricVertexChartData.transition_analyticAt_ne_zero R.toricVertexChartData D i j x hx).1)
    (fun i j x hx => (ToricVertexChartData.transition_analyticAt_ne_zero R.toricVertexChartData D i j x hx).2)
    (R.toricDivisorMetric D))

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The metric in the adapted charts represents the original toric curvature class. -/
theorem adaptedToricDivisorCurvatureClass_eq_change (D : InvariantDivisor) :
    R.adaptedToricDivisorCurvatureClass D =
      atlasDeRhamTwo_change R.ambient_transition normalizationCanonicalCorrectionCharts_transition_analyticAt
        R.transition_to_correction correction_cover (normalizationToricDivisorCurvatureClass D) := by
  let h := ToricVertexChartData.transition_analyticAt_ne_zero R.combinedVertexData D
  let n : ChartHermitianLineMetric (fun q => R.combinedChart (.inr q))
      (fun i j => ToricVertexChartData.transition R.combinedVertexData D (.inr i) (.inr j)) :=
    normalizationToricDivisorReferenceMetric D
  symm
  exact chartHermitianLineMetric_curvatureClass_changeAtlas R.ambient_transition
    normalizationCanonicalCorrectionCharts_transition_analyticAt R.transition_to_correction correction_cover
    (fun i j x hx => (h (.inl i) (.inl j) x hx).1) (fun i j x hx => (h (.inl i) (.inl j) x hx).2)
    (fun i j x hx => (h (.inr i) (.inr j) x hx).1) (fun i j x hx => (h (.inr i) (.inr j) x hx).2)
    (fun i j x hx => (h (.inl i) (.inr j) x hx).1) (fun i j x hx => (h (.inl i) (.inr j) x hx).2)
    (R.toricDivisorMetric D) n
    (n.reframeAtlas_density correction_cover h
      (ToricVertexChartData.transition_cocycle R.combinedVertexData D) R.transition_to_correction)

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The adapted curvature classes of toric divisors form an additive map. -/
def adaptedToricDivisorAddHom : InvariantDivisor →+ AtlasDeRhamTwo (c R) (holomorphicAtlasDerivative (c R)) := by
  let L := atlasDeRhamTwo_change R.ambient_transition normalizationCanonicalCorrectionCharts_transition_analyticAt
    R.transition_to_correction correction_cover
  have hL (D : InvariantDivisor) : R.adaptedToricDivisorCurvatureClass D =
      L (normalizationToricDivisorCurvatureClass D) := R.adaptedToricDivisorCurvatureClass_eq_change D
  refine { toFun := R.adaptedToricDivisorCurvatureClass, map_zero' := ?_, map_add' := ?_ }
  · rw [hL]
    have hZ : normalizationToricDivisorCurvatureClass 0 = 0 := normalizationToricDivisorCurvatureAddHom.map_zero
    rw [hZ]
    exact L.map_zero
  · intro D E
    rw [hL (D + E), hL D, hL E, normalizationToricDivisorCurvatureClass_add]
    exact L.map_add _ _

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The adapted metric represents the pullback class in the ordinary de Rham space. -/
theorem adaptedToricDivisorCurvatureClass_eq_ordinary (D : InvariantDivisor) :
    R.adaptedToricDivisorCurvatureClass D =
      normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover
        (normalizationToricDivisorCurvatureClassOrdinary D) := by
  let O (q : M) := (normalizationComplexPoint_has_analyticChart q).choose
  let o (q : M) := (O q).chart
  have hOO (i j : M) (x : V) (hx : x ∈ ((o i).symm.trans (o j)).source) :
      AnalyticAt ℂ ((o i).symm.trans (o j)) x := (O i).transition_analyticAt (O j) x hx.1 hx.2
  have hCO (i : R.indices) (j : M) (x : V) (hx : x ∈ ((c R i).symm.trans (o j)).source) :
      AnalyticAt ℂ ((c R i).symm.trans (o j)) x :=
    (R.analyticChart i).transition_analyticAt (O j) x hx.1 hx.2
  have hOD (i j : M) (x : V) (hx : x ∈ ((o i).symm.trans (d j)).source) :
      AnalyticAt ℂ ((o i).symm.trans (d j)) x :=
    (O i).transition_analyticAt (C j).ambient x hx.1 ((C j).source_subset_ambient hx.2)
  have hO (q : M) : q ∈ (o q).source := (normalizationComplexPoint_has_analyticChart q).choose_spec
  let β := normalizationToricDivisorCurvatureClass D
  change R.adaptedToricDivisorCurvatureClass D =
    atlasDeRhamTwo_change R.ambient_transition hOO hCO hO
      (atlasDeRhamTwo_change hOO normalizationCanonicalCorrectionCharts_transition_analyticAt hOD correction_cover β)
  rw [atlasDeRhamTwo_change_comp R.ambient_transition hOO hCO hO
    normalizationCanonicalCorrectionCharts_transition_analyticAt R.transition_to_correction hOD correction_cover]
  exact R.adaptedToricDivisorCurvatureClass_eq_change D

/-- In the adapted atlas the toric representative of the canonical cube
is the actual analytic canonical curvature class. -/
theorem adaptedToricDivisorCurvatureClass_canonicalCube :
    R.adaptedToricDivisorCurvatureClass canonicalCubeBaseDivisor =
      normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover normalizationCanonicalCubeCurvatureClass := by
  rw [R.adaptedToricDivisorCurvatureClass_eq_ordinary, normalizationToricDivisorCurvatureClassOrdinary,
    normalizationToricDivisorCurvatureClass_canonicalCube, normalizationCanonicalCubeCurvatureClass_changeAtlas]

end NormalizationExceptionalDivisorAtlas

section OrdinaryAtlas

private abbrev ordinaryChart (q : M) := (normalizationComplexPoint_has_analyticChart q).choose
private abbrev oc (q : M) := (ordinaryChart q).chart
private abbrev ordinaryToricData (q : M) := chartVertexData (ordinaryChart q)

private def ordinaryCorrectionChart : M ⊕ M → OpenPartialHomeomorph M V := Sum.elim oc d

private def ordinaryCorrectionVertexData (i : M ⊕ M) :
    ToricVertexChartData (ordinaryCorrectionChart i) normalizationComplexProjection :=
  match i with
  | .inl q => ordinaryToricData q
  | .inr q => correctionVertexData q

private theorem ordinaryToCorrection_analyticAt (i j : M) (x : V) (hx : x ∈ ((oc i).symm.trans (d j)).source) :
    AnalyticAt ℂ ((oc i).symm.trans (d j)) x :=
  (ordinaryChart i).transition_analyticAt (C j).ambient x hx.1 ((C j).source_subset_ambient hx.2)

private theorem correctionAtlas_covers (q : M) : q ∈ (d q).source := by
  letI := normalizationCanonicalCorrectionChartedSpace
  exact mem_chart_source V q

/-- The toric vertex coordinates associated with an ordinary analytic chart. -/
def normalizationOrdinaryToricVertexData (q : M) : ToricVertexChartData (oc q) normalizationComplexProjection :=
  ordinaryToricData q

set_option backward.isDefEq.respectTransparency false in
/-- The pullback divisor metric in the chosen ordinary analytic atlas. -/
def normalizationOrdinaryToricDivisorMetric (D : InvariantDivisor) :
    ChartHermitianLineMetric oc (ToricVertexChartData.transition normalizationOrdinaryToricVertexData D) := by
  let m : ChartHermitianLineMetric (fun q => ordinaryCorrectionChart (.inr q))
      (fun i j => ToricVertexChartData.transition ordinaryCorrectionVertexData D (.inr i) (.inr j)) :=
    normalizationToricDivisorReferenceMetric D
  exact m.reframeAtlas (s := id) correctionAtlas_covers
    (ToricVertexChartData.transition_analyticAt_ne_zero ordinaryCorrectionVertexData D)
    (ToricVertexChartData.transition_cocycle ordinaryCorrectionVertexData D) ordinaryToCorrection_analyticAt

private theorem ordinary_analyticAt (i j : M) (x : V) (hx : x ∈ ((oc i).symm.trans (oc j)).source) :
    AnalyticAt ℂ ((oc i).symm.trans (oc j)) x :=
  (ordinaryChart i).transition_analyticAt (ordinaryChart j) x hx.1 hx.2

/-- A closed curvature representative of the ordinary toric divisor class. -/
def normalizationOrdinaryToricDivisorCurvature (D : InvariantDivisor) :
    closedChartTwoForms oc (holomorphicAtlasDerivative oc) :=
  let h := ToricVertexChartData.transition_analyticAt_ne_zero normalizationOrdinaryToricVertexData D
  chartHermitianLineMetricCurvature oc (holomorphicAtlasDerivative oc)
    (ToricVertexChartData.transition normalizationOrdinaryToricVertexData D) ordinary_analyticAt
    (fun i j x hx => (ordinary_analyticAt i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (h i j x hx).1) (fun i j x hx => (h i j x hx).2)
    (normalizationOrdinaryToricDivisorMetric D)

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary toric metric represents the toric pullback class. -/
theorem normalizationToricDivisorCurvatureClassOrdinary_eq_mk (D : InvariantDivisor) :
    normalizationToricDivisorCurvatureClassOrdinary D = Submodule.Quotient.mk (normalizationOrdinaryToricDivisorCurvature D) := by
  let h := ToricVertexChartData.transition_analyticAt_ne_zero ordinaryCorrectionVertexData D
  let m : ChartHermitianLineMetric (fun q => ordinaryCorrectionChart (.inr q))
      (fun i j => ToricVertexChartData.transition ordinaryCorrectionVertexData D (.inr i) (.inr j)) :=
    normalizationToricDivisorReferenceMetric D
  exact chartHermitianLineMetric_curvatureClass_changeAtlas ordinary_analyticAt
    normalizationCanonicalCorrectionCharts_transition_analyticAt ordinaryToCorrection_analyticAt correctionAtlas_covers
    (fun i j x hx => (h (.inl i) (.inl j) x hx).1) (fun i j x hx => (h (.inl i) (.inl j) x hx).2)
    (fun i j x hx => (h (.inr i) (.inr j) x hx).1) (fun i j x hx => (h (.inr i) (.inr j) x hx).2)
    (fun i j x hx => (h (.inl i) (.inr j) x hx).1) (fun i j x hx => (h (.inl i) (.inr j) x hx).2)
    (normalizationOrdinaryToricDivisorMetric D) m
    (m.reframeAtlas_density correctionAtlas_covers h
      (ToricVertexChartData.transition_cocycle ordinaryCorrectionVertexData D) ordinaryToCorrection_analyticAt)

end OrdinaryAtlas

end

end Uniruledness.AbelianCover
