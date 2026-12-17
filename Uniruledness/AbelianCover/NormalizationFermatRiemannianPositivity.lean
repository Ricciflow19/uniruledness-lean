import Uniruledness.AbelianCover.FermatPowerNativeProductScalarCurvature
import Uniruledness.AbelianCover.ExceptionalWallRealification
import Uniruledness.AbelianCover.NormalizationStokes

/-!
# Transporting a positive Riemannian scalar curvature metric to the examples
-/

namespace Uniruledness.AbelianCover

open Bundle
open scoped ContDiff Manifold

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev I := Fin 3 × Fin 2
private abbrev F (m : ℕ) := Fin m → ℂ
private abbrev T (m : ℕ) := Fin m → fermatProjectiveComplexCurve
private abbrev J (m : ℕ) := Fin m × Fin 2

local instance productPositive_normalizationChartedSpace : ChartedSpace V Z :=
  normalizationComplexAnalyticChartedSpace
local instance productPositive_normalizationRealManifold : IsManifold (𝓘(ℝ, V)) ω Z :=
  normalizationComplexPoints_isRealManifold
local instance productPositive_fermatPowerChartedSpace (m : ℕ) : ChartedSpace (F m) (T m) :=
  fermatPowerChartedSpace m
local instance productPositive_fermatPowerRealManifold (m : ℕ) : IsManifold (𝓘(ℝ, F m)) ω (T m) :=
  fermatPower_isManifold m ℝ

/-- The native smooth Riemannian metrics on the compact threefold. -/
abbrev NormalizationSmoothRiemannianMetric :=
  ContMDiffRiemannianMetric (𝓘(ℝ, V)) ∞ V (TangentSpace (M := Z) (𝓘(ℝ, V)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.constructorNameAsVariable false in
/-- Any positive-scalar-curvature metric on the threefold gives a
positive-scalar-curvature metric on every product in the construction. -/
theorem normalizationFermatProduct_riemannianScalarPositive {m : ℕ}
    (g : NormalizationSmoothRiemannianMetric)
    (p : Z) (q : T m) (x : I ⊕ J m → ℝ)
    (hZ : exceptionalWallComplexToReal.symm (firstCoordinateProjection x) ∈ (chartAt V p).target)
    (hF : fermatPowerRealCoordinateEquiv m (secondCoordinateProjection x) ∈ (chartAt (F m) q).target)
    (hg : let G := riemannianMetricCoordinateMatrix g p exceptionalWallComplexToReal.symm
      0 < coordinateScalarCurvature G (coordinateChristoffel G) (firstCoordinateProjection x)) :
    let P := riemannianProductMetricCoordinateMatrix g (fermatPowerSmoothRiemannianMetric m)
      (p, q) exceptionalWallComplexToReal.symm (fermatPowerRealCoordinateEquiv m)
    0 < coordinateScalarCurvature P (coordinateChristoffel P) x := by
  let e := exceptionalWallComplexToReal.symm
  let G := riemannianMetricCoordinateMatrix g p e
  let P := riemannianProductMetricCoordinateMatrix g (fermatPowerSmoothRiemannianMetric m)
    (p, q) e (fermatPowerRealCoordinateEquiv m)
  have hEq : coordinateScalarCurvature P (coordinateChristoffel P) x =
      coordinateScalarCurvature G (coordinateChristoffel G) (firstCoordinateProjection x) :=
    fermatPowerNativeProductCoordinateScalarCurvature_eq g p q e x hZ hF
  change 0 < coordinateScalarCurvature G (coordinateChristoffel G) (firstCoordinateProjection x) at hg
  change 0 < coordinateScalarCurvature P (coordinateChristoffel P) x
  rwa [hEq]

end

end Uniruledness.AbelianCover
