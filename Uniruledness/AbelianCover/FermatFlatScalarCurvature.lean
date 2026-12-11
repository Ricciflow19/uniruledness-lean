import Uniruledness.AbelianCover.CoordinateMetricGerms
import Uniruledness.AbelianCover.FermatRiemannianMetric

/-!
# Zero scalar curvature of the Fermat translation metric
-/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Set
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev E := fermatProjectiveComplexCurve
private abbrev I := 𝓘(ℝ, ℂ)

local instance : ChartedSpace ℂ E := fermatTranslationChartedSpace
local instance : IsManifold I ω E := fermatTranslationChartedSpace_isManifold ℝ

private abbrev V := TangentSpace (M := E) I

/-- The real affine coordinates of the complex model plane. -/
def fermatRealCoordinateEquiv : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  Complex.basisOneI.equivFun.symm.toContinuousLinearEquiv

/-- The model Gram matrix for the real basis of the Fermat chart. -/
def fermatModelMetricMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => inner ℝ (Complex.basisOneI i) (Complex.basisOneI j)

/-- Evaluate the translation metric on the actual coordinate vectors
in the real affine coordinates of the chart at `p`. -/
def fermatCoordinateMetric (p : E) (z : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let q := (chartAt ℂ p).symm (fermatRealCoordinateEquiv z)
  fun i j => (inner ℝ : ℂ → ℂ → ℝ)
    (show ℂ from (trivializationAt ℂ V p).symm q (Complex.basisOneI i))
    (show ℂ from (trivializationAt ℂ V p).symm q (Complex.basisOneI j))

theorem fermatCoordinateMetric_eq_model (p : E) (z : Fin 2 → ℝ)
    (hz : fermatRealCoordinateEquiv z ∈ (chartAt ℂ p).target) :
    fermatCoordinateMetric p z = fermatModelMetricMatrix := by
  have hq := (chartAt ℂ p).map_target hz
  ext i j
  simp only [fermatCoordinateMetric, fermatModelMetricMatrix, fermatTangentTrivialization_symm p _ hq]

/-- The smooth Fermat translation metric has zero scalar curvature
in every real chart. -/
theorem fermatCoordinateScalarCurvature_zero (p : E) (z : Fin 2 → ℝ)
    (hz : fermatRealCoordinateEquiv z ∈ (chartAt ℂ p).target) :
    coordinateScalarCurvature (fermatCoordinateMetric p)
      (coordinateChristoffel (fermatCoordinateMetric p)) z = 0 := by
  have hTarget := (chartAt ℂ p).open_target.eventually_mem hz
  have hNear : fermatCoordinateMetric p =ᶠ[𝓝 z] fun _ => fermatModelMetricMatrix :=
    (fermatRealCoordinateEquiv.continuous.continuousAt.eventually hTarget).mono
      (fun w hw => fermatCoordinateMetric_eq_model p w hw)
  rw [coordinateScalarCurvature_metric_congr hNear, coordinateScalarCurvature_const]

end

end Uniruledness.AbelianCover
