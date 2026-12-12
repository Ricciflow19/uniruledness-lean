import Uniruledness.AbelianCover.FermatPowerFlatScalarCurvature
import Uniruledness.AbelianCover.RiemannianProductCoordinateMetric

/-!
# Scalar curvature of the native Riemannian product with a Fermat power
-/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev V (m : ℕ) := Fin m → ℂ
private abbrev E := fermatProjectiveComplexCurve
private abbrev T (m : ℕ) := Fin m → E
private abbrev J (m : ℕ) := Fin m × Fin 2
private abbrev R (m : ℕ) := 𝓘(ℝ, V m)

local instance fermatNativeScalarCharts (m : ℕ) : ChartedSpace (V m) (T m) :=
  fermatPowerChartedSpace m
local instance fermatNativeScalarManifold (m : ℕ) : IsManifold (R m) ω (T m) :=
  fermatPower_isManifold m ℝ

/-- The flat Fermat power metric used with arbitrary smooth metrics
on the other factor. -/
def fermatPowerSmoothRiemannianMetric (m : ℕ) :
    ContMDiffRiemannianMetric (R m) ∞ (V m) (TangentSpace (M := T m) (R m)) :=
  { fermatPowerRiemannianMetric m with
    contMDiff := (fermatPowerRiemannianMetric m).contMDiff.of_le le_top }

private theorem fermatPower_nativeCoordinateMatrix_eq_one {m : ℕ} (p : T m) (z : J m → ℝ)
    (hz : fermatPowerRealCoordinateEquiv m z ∈ (chartAt (V m) p).target) :
    riemannianMetricCoordinateMatrix (fermatPowerSmoothRiemannianMetric m) p
      (fermatPowerRealCoordinateEquiv m) z = 1 := by
  let e := fermatPowerRealCoordinateEquiv m
  let q := (chartAt (V m) p).symm (e z)
  have hq : q ∈ (chartAt (V m) p).source := (chartAt (V m) p).map_target hz
  ext i j
  rw [riemannianMetricCoordinateMatrix_apply, tangentMetricChartForm_apply _ p q hq,
    fermatPowerTangentCoordChange_eq_id p q q hq (mem_chart_source _ q)]
  exact fermatPowerModelInner_coordinate_basis m i j

variable {I U M : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [TopologicalSpace M] [ChartedSpace U M] [IsManifold (𝓘(ℝ, U)) ω M]

/-- The smooth native product of a metric with the flat metric
on a finite Fermat power has the same scalar curvature as the
first metric in the actual product charts. -/
theorem fermatPowerNativeProductCoordinateScalarCurvature_eq {m : ℕ}
    (g : ContMDiffRiemannianMetric (𝓘(ℝ, U)) ∞ U (TangentSpace (M := M) (𝓘(ℝ, U))))
    (p : M) (q : T m) (e : (I → ℝ) ≃L[ℝ] U) (x : I ⊕ J m → ℝ)
    (hM : e (firstCoordinateProjection x) ∈ (chartAt U p).target)
    (hF : fermatPowerRealCoordinateEquiv m (secondCoordinateProjection x) ∈ (chartAt (V m) q).target) :
    let G := riemannianMetricCoordinateMatrix g p e
    let P := riemannianProductMetricCoordinateMatrix g (fermatPowerSmoothRiemannianMetric m)
      (p, q) e (fermatPowerRealCoordinateEquiv m)
    coordinateScalarCurvature P (coordinateChristoffel P) x =
      coordinateScalarCurvature G (coordinateChristoffel G) (firstCoordinateProjection x) := by
  let G := riemannianMetricCoordinateMatrix g p e
  let F := fermatPowerCoordinateMetric q
  let a := fermatPowerRealCoordinateEquiv m
  let P := riemannianProductMetricCoordinateMatrix g (fermatPowerSmoothRiemannianMetric m) (p, q) e a
  change coordinateScalarCurvature P (coordinateChristoffel P) x =
    coordinateScalarCurvature G (coordinateChristoffel G) (firstCoordinateProjection x)
  have hM' : ∀ᶠ y in 𝓝 x, e (firstCoordinateProjection y) ∈ (chartAt U p).target :=
    (e.continuous.comp (firstCoordinateProjection : (I ⊕ J m → ℝ) →L[ℝ] (I → ℝ)).continuous).continuousAt.eventually
      ((chartAt U p).open_target.eventually_mem hM)
  have hF' : ∀ᶠ y in 𝓝 x, a (secondCoordinateProjection y) ∈ (chartAt (V m) q).target :=
    (a.continuous.comp (secondCoordinateProjection : (I ⊕ J m → ℝ) →L[ℝ] (J m → ℝ)).continuous).continuousAt.eventually
      ((chartAt (V m) q).open_target.eventually_mem hF)
  have hEq : P =ᶠ[𝓝 x] productCoordinateMetric G F := by
    filter_upwards [hM', hF'] with y hy hz
    rw [show P y = productCoordinateMetric G
        (riemannianMetricCoordinateMatrix (fermatPowerSmoothRiemannianMetric m) q a) y from
      riemannianProductMetricCoordinateMatrix_eq g (fermatPowerSmoothRiemannianMetric m) (p, q) e a y hy hz]
    simp only [productCoordinateMetric, F, a, fermatPower_nativeCoordinateMatrix_eq_one q _ hz,
      fermatPowerCoordinateMetric_eq_one q _ hz]
  have hg (i j : I) : ContDiffAt ℝ 2 (fun y => G y i j) (firstCoordinateProjection x) :=
    (riemannianMetricCoordinateMatrix_contDiffAt g p e _ hM i j).of_le (by simp)
  have hDet : IsUnit (G (firstCoordinateProjection x)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (riemannianMetricCoordinateMatrix_posDef g p e _ hM).isUnit
  rw [coordinateScalarCurvature_metric_congr hEq]
  exact fermatPowerProductCoordinateScalarCurvature_eq G q x hF hg hDet

end

end Uniruledness.AbelianCover
