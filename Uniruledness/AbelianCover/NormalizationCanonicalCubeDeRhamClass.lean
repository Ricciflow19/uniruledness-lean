import Uniruledness.AbelianCover.NormalizationCanonicalCubeReferenceMetric
import Uniruledness.AbelianCover.RealOneOneChartClasses

/-!
# The real canonical cube curvature class on the normalization
-/

namespace Uniruledness.AbelianCover

open scoped ContDiff

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance normalizationCurvatureClass_charted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

private abbrev c (i : Z) := chartAt V i
private abbrev A (i j : Z) (x : V) := fderiv ℂ ((c i).symm.trans (c j)) x

/-- The canonical cube frame factor in the ordinary analytic atlas. -/
def normalizationCanonicalCubeFrameFactor (i j : Z) (x : V) : ℂ :=
  ((complexChartTransitionMatrix ((c i).symm.trans (c j)) x).det⁻¹) ^ 3

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem canonicalCubeFrameDet_ne_zero (i j : Z) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :
    (complexChartTransitionMatrix ((c i).symm.trans (c j)) x).det ≠ 0 := by
  let T := (c i).symm.trans (c j)
  exact complexChartTransitionMatrix_det_ne_zero T x hx
    (normalizationComplexPoints_chartTransition_analyticAt i j x hx).differentiableAt
    (normalizationComplexPoints_chartTransition_analyticAt j i (T x) (T.map_source hx)).differentiableAt

private theorem canonicalCubeFrameFactor_analyticAt (i j : Z) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :
    AnalyticAt ℂ (normalizationCanonicalCubeFrameFactor i j) x :=
  ((complexChartTransitionMatrix_det_analyticAt
    (normalizationComplexPoints_chartTransition_analyticAt i j x hx)).inv (canonicalCubeFrameDet_ne_zero i j x hx)).pow 3

private theorem canonicalCubeFrameFactor_ne_zero (i j : Z) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :
    normalizationCanonicalCubeFrameFactor i j x ≠ 0 :=
  pow_ne_zero 3 (inv_ne_zero (canonicalCubeFrameDet_ne_zero i j x hx))

/-- A smooth Hermitian metric for the canonical cube on the normalization. -/
def normalizationCanonicalCubeReferenceMetric : ChartHermitianLineMetric c normalizationCanonicalCubeFrameFactor where
  density := normalizationComplexPoints_exists_smoothCanonicalCubeReferenceDensity.choose
  smooth := normalizationComplexPoints_exists_smoothCanonicalCubeReferenceDensity.choose_spec.1
  positive := normalizationComplexPoints_exists_smoothCanonicalCubeReferenceDensity.choose_spec.2.1
  transition := normalizationComplexPoints_exists_smoothCanonicalCubeReferenceDensity.choose_spec.2.2

/-- The closed curvature form of a metric on the analytic canonical cube. -/
def normalizationCanonicalCubeCurvatureRepresentative (m : ChartHermitianLineMetric c normalizationCanonicalCubeFrameFactor) :
    closedChartTwoForms c A :=
  chartHermitianLineMetricCurvature c A normalizationCanonicalCubeFrameFactor
    normalizationComplexPoints_chartTransition_analyticAt
    (fun i j x hx => (normalizationComplexPoints_chartTransition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
    canonicalCubeFrameFactor_analyticAt canonicalCubeFrameFactor_ne_zero m

/-- The canonical cube curvature class, represented by a smooth
reference metric in the normalization's analytic atlas. -/
def normalizationCanonicalCubeCurvatureClass : AtlasDeRhamTwo c A :=
  Submodule.Quotient.mk (normalizationCanonicalCubeCurvatureRepresentative normalizationCanonicalCubeReferenceMetric)

/-- Every smooth Hermitian metric on the canonical cube represents
the same real curvature class. -/
theorem normalizationCanonicalCubeCurvatureClass_eq (m : ChartHermitianLineMetric c normalizationCanonicalCubeFrameFactor) :
    (Submodule.Quotient.mk (normalizationCanonicalCubeCurvatureRepresentative m) : AtlasDeRhamTwo c A) =
      normalizationCanonicalCubeCurvatureClass :=
  chartHermitianLineMetric_curvatureClass_eq c A normalizationCanonicalCubeFrameFactor
    normalizationComplexPoints_chartTransition_analyticAt
    (fun i j x hx => (normalizationComplexPoints_chartTransition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
    canonicalCubeFrameFactor_analyticAt canonicalCubeFrameFactor_ne_zero m normalizationCanonicalCubeReferenceMetric

set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical cube curvature class lies in the real (1,1) subspace
of the normalization. -/
theorem normalizationCanonicalCubeCurvatureClass_mem_realOneOne :
    normalizationCanonicalCubeCurvatureClass ∈ realOneOneChartClasses c A := by
  refine ⟨normalizationCanonicalCubeCurvatureRepresentative normalizationCanonicalCubeReferenceMetric, ?_, rfl⟩
  exact chartHermitianLineMetric_curvature_mem_realOneOneChartForms c A normalizationCanonicalCubeFrameFactor
    normalizationComplexPoints_chartTransition_analyticAt
    (fun i j x hx => (normalizationComplexPoints_chartTransition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
    canonicalCubeFrameFactor_analyticAt canonicalCubeFrameFactor_ne_zero normalizationCanonicalCubeReferenceMetric

end

end Uniruledness.AbelianCover
