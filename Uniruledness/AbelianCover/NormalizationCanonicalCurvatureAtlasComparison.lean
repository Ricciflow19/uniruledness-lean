import Uniruledness.AbelianCover.HermitianCanonicalCubeAtlasChange
import Uniruledness.AbelianCover.NormalizationCanonicalCubeDeRhamClass
import Uniruledness.AbelianCover.NormalizationToricDivisorCurvatureClasses

/-!
# Canonical curvature in the ordinary and branch correction atlases
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

private abbrev ordinary (i : Z) := (normalizationComplexPoint_has_analyticChart i).choose
private abbrev correction := normalizationCanonicalCorrectionChart
private abbrev c (i : Z) := (ordinary i).chart
private abbrev d (i : Z) := (correction i).chart

private theorem c_cover (i : Z) : i ∈ (c i).source :=
  (normalizationComplexPoint_has_analyticChart i).choose_spec

private theorem d_cover (i : Z) : i ∈ (d i).source := by
  letI := normalizationCanonicalCorrectionChartedSpace
  exact mem_chart_source V i

private theorem c_analyticAt (i j : Z) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :
    AnalyticAt ℂ ((c i).symm.trans (c j)) x :=
  (ordinary i).transition_analyticAt (ordinary j) x hx.1 hx.2

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem c_to_d_analyticAt (i j : Z) (x : V) (hx : x ∈ ((c i).symm.trans (d j)).source) :
    AnalyticAt ℂ ((c i).symm.trans (d j)) x :=
  (ordinary i).transition_analyticAt (correction j).ambient x hx.1
    ((correction j).source_subset_ambient hx.2)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem d_to_c_analyticAt (i j : Z) (x : V) (hx : x ∈ ((d i).symm.trans (c j)).source) :
    AnalyticAt ℂ ((d i).symm.trans (c j)) x :=
  (correction i).ambient.transition_analyticAt (ordinary j) x
    ((correction i).domain_subset ((correction i).target_subset_domain hx.1)) hx.2

/-- Express an ordinary de Rham class in the normalization's branch correction atlas. -/
def normalizationDeRhamToCorrectionAtlas :
    AtlasDeRhamTwo c (holomorphicAtlasDerivative c) →ₗ[ℝ] AtlasDeRhamTwo d (holomorphicAtlasDerivative d) :=
  atlasDeRhamTwo_change (s := id) normalizationCanonicalCorrectionCharts_transition_analyticAt c_analyticAt
    d_to_c_analyticAt c_cover

/-- Express a branch correction class in the normalization's ordinary atlas. -/
def normalizationDeRhamToOrdinaryAtlas :
    AtlasDeRhamTwo d (holomorphicAtlasDerivative d) →ₗ[ℝ] AtlasDeRhamTwo c (holomorphicAtlasDerivative c) :=
  atlasDeRhamTwo_change (s := id) c_analyticAt normalizationCanonicalCorrectionCharts_transition_analyticAt
    c_to_d_analyticAt d_cover

/-- The two atlases give isomorphic real degree-two de Rham spaces. -/
def normalizationDeRhamCorrectionAtlasEquiv :
    AtlasDeRhamTwo c (holomorphicAtlasDerivative c) ≃ₗ[ℝ] AtlasDeRhamTwo d (holomorphicAtlasDerivative d) :=
  LinearEquiv.ofLinearMap normalizationDeRhamToCorrectionAtlas normalizationDeRhamToOrdinaryAtlas
    (by
      apply LinearMap.ext
      intro a
      exact atlasDeRhamTwo_change_roundTrip (s := id) (t := id) normalizationCanonicalCorrectionCharts_transition_analyticAt
        c_analyticAt d_to_c_analyticAt c_cover c_to_d_analyticAt d_cover a)
    (by
      apply LinearMap.ext
      intro a
      exact atlasDeRhamTwo_change_roundTrip (s := id) (t := id) c_analyticAt
        normalizationCanonicalCorrectionCharts_transition_analyticAt c_to_d_analyticAt d_cover d_to_c_analyticAt c_cover a)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The curvature class defined in the ordinary analytic coordinates
agrees with the same class in the branch correction coordinates. -/
theorem normalizationCanonicalCubeCurvatureClass_changeAtlas :
    normalizationDeRhamToOrdinaryAtlas normalizationCorrectionAnalyticCubeCurvatureClass =
      normalizationCanonicalCubeCurvatureClass :=
  canonicalCubeCurvatureClass_change c d id c_analyticAt normalizationCanonicalCorrectionCharts_transition_analyticAt
    c_to_d_analyticAt d_to_c_analyticAt d_cover normalizationCorrectionAnalyticCubeMetric normalizationCanonicalCubeReferenceMetric

/-- The toric divisor curvature class expressed in the ordinary normalization atlas. -/
def normalizationToricDivisorCurvatureClassOrdinary (d : InvariantDivisor) :
    AtlasDeRhamTwo c (holomorphicAtlasDerivative c) :=
  normalizationDeRhamToOrdinaryAtlas (normalizationToricDivisorCurvatureClass d)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical cube class used in the ordinary coordinate curvature
integral is the real curvature class of the toric divisor (-3P+2H). -/
theorem normalizationCanonicalCubeCurvatureClass_ordinary_coordinates :
    normalizationCanonicalCubeCurvatureClass =
      (-3 : ℤ) • normalizationToricDivisorCurvatureClassOrdinary (liftCoordinates ⟨1, 0, 0⟩) +
        (2 : ℤ) • normalizationToricDivisorCurvatureClassOrdinary (liftCoordinates ⟨0, 0, 1⟩) := by
  rw [← normalizationCanonicalCubeCurvatureClass_changeAtlas,
    normalizationCorrectionCanonicalCubeCurvatureClass_coordinates,
    map_add, map_zsmul, map_zsmul] <;> rfl

end

end Uniruledness.AbelianCover
