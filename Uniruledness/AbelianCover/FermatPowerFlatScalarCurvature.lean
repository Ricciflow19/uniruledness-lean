import Uniruledness.AbelianCover.CoordinateMetricRegularity
import Uniruledness.AbelianCover.FermatPowerRiemannianMetric

/-!
# Scalar curvature on products with any number of Fermat factors
-/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev E := fermatProjectiveComplexCurve
private abbrev V (m : ℕ) := Fin m → ℂ
private abbrev T (m : ℕ) := Fin m → E
private abbrev J (m : ℕ) := Fin m × Fin 2
private abbrev R (m : ℕ) := 𝓘(ℝ, V m)

local instance (m : ℕ) : ChartedSpace (V m) (T m) := fermatPowerChartedSpace m
local instance (m : ℕ) : IsManifold (R m) ω (T m) := fermatPower_isManifold m ℝ

private abbrev FV (m : ℕ) := TangentSpace (M := T m) (R m)

/-- Read the smooth power metric on the coordinate vectors in one
real chart. -/
def fermatPowerCoordinateMetric {m : ℕ} (p : T m) (z : J m → ℝ) : Matrix (J m) (J m) ℝ :=
  let e := fermatPowerRealCoordinateEquiv m
  let q := (chartAt (V m) p).symm (e z)
  let A := (trivializationAt (V m) (FV m) p).symm q
  fun i j => fermatPowerModelInner m (show V m from A (e (Pi.single i 1)))
    (show V m from A (e (Pi.single j 1)))

theorem fermatPowerCoordinateMetric_eq_one {m : ℕ} (p : T m) (z : J m → ℝ)
    (hz : fermatPowerRealCoordinateEquiv m z ∈ (chartAt (V m) p).target) :
    fermatPowerCoordinateMetric p z = 1 := by
  have hq := (chartAt (V m) p).map_target hz
  ext i j
  simp only [fermatPowerCoordinateMetric, fermatPowerTangentTrivialization_symm p _ hq,
    fermatPowerModelInner_coordinate_basis]

theorem fermatPowerCoordinateScalarCurvature_zero {m : ℕ} (p : T m) (z : J m → ℝ)
    (hz : fermatPowerRealCoordinateEquiv m z ∈ (chartAt (V m) p).target) :
    coordinateScalarCurvature (fermatPowerCoordinateMetric p)
      (coordinateChristoffel (fermatPowerCoordinateMetric p)) z = 0 := by
  have hTarget := (chartAt (V m) p).open_target.eventually_mem hz
  have hNear : fermatPowerCoordinateMetric p =ᶠ[𝓝 z] fun _ => 1 :=
    ((fermatPowerRealCoordinateEquiv m).continuous.continuousAt.eventually hTarget).mono
      (fun w hw => fermatPowerCoordinateMetric_eq_one p w hw)
  rw [coordinateScalarCurvature_metric_congr hNear, coordinateScalarCurvature_const]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A product with any finite number of Fermat factors preserves the
scalar curvature of its first metric in the real product coordinates. -/
theorem fermatPowerProductCoordinateScalarCurvature_eq {m : ℕ}
    (g : (I → ℝ) → Matrix I I ℝ) (p : T m) (x : I ⊕ J m → ℝ)
    (hF : fermatPowerRealCoordinateEquiv m (secondCoordinateProjection x) ∈ (chartAt (V m) p).target)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) (firstCoordinateProjection x))
    (hDet : IsUnit (g (firstCoordinateProjection x)).det) :
    coordinateScalarCurvature (productCoordinateMetric g (fermatPowerCoordinateMetric p))
      (coordinateChristoffel (productCoordinateMetric g (fermatPowerCoordinateMetric p))) x =
      coordinateScalarCurvature g (coordinateChristoffel g) (firstCoordinateProjection x) := by
  let s : (I ⊕ J m → ℝ) →L[ℝ] (J m → ℝ) := secondCoordinateProjection
  have hNear := ((fermatPowerRealCoordinateEquiv m).continuous.comp s.continuous).continuousAt.eventually
    ((chartAt (V m) p).open_target.eventually_mem hF)
  have hEq : productCoordinateMetric g (fermatPowerCoordinateMetric p) =ᶠ[𝓝 x]
      productCoordinateMetric g (fun _ : J m → ℝ => 1) := by
    filter_upwards [hNear] with y hy
    change fermatPowerRealCoordinateEquiv m (secondCoordinateProjection y) ∈ (chartAt (V m) p).target at hy
    unfold productCoordinateMetric
    rw [fermatPowerCoordinateMetric_eq_one p (secondCoordinateProjection y) hy]
  rw [coordinateScalarCurvature_metric_congr hEq]
  exact coordinateScalarCurvature_product_const_of_contDiffAt g 1 x hg hDet (by simp)

end

end Uniruledness.AbelianCover
