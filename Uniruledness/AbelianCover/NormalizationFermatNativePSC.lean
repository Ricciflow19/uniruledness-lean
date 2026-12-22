import Uniruledness.AbelianCover.NormalizationFermatProductPSC
import Uniruledness.AbelianCover.FermatPowerNativeProductScalarCurvature
import Uniruledness.AbelianCover.RiemannianProductSelfModel

/-!
# Unconditional native positive scalar curvature in all constructed dimensions
-/

namespace Uniruledness.AbelianCover

open Bundle Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev E (m : ℕ) := Fin m → ℂ
private abbrev T (m : ℕ) := Fin m → fermatProjectiveComplexCurve
private abbrev X (m : ℕ) := Z × T m
private abbrev J := Fin 3 × Fin 2
private abbrev L (m : ℕ) := Fin m × Fin 2
private abbrev R (m : ℕ) := 𝓘(ℝ,V × E m)

local instance normalizationFermatNativeBaseCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance normalizationFermatNativeBaseSmooth : IsManifold 𝓘(ℝ,V) ω Z := normalizationComplexPoints_isRealManifold
local instance normalizationFermatNativePowerCharts (m : ℕ) : ChartedSpace (E m) (T m) := fermatPowerChartedSpace m
local instance normalizationFermatNativePowerSmooth (m : ℕ) : IsManifold 𝓘(ℝ,E m) ω (T m) := fermatPower_isManifold m ℝ
local instance normalizationFermatNativeProductCharts (m : ℕ) : ChartedSpace (V × E m) (X m) := productSelfChartedSpace
local instance normalizationFermatNativeProductSmooth (m : ℕ) : IsManifold (R m) ω (X m) := productSelf_isManifold

/-- The native product coordinate basis on the threefold and the
finite power of the fixed Fermat cubic. -/
def normalizationFermatNativeCoordinateBasis (m : ℕ) :
    (J ⊕ L m → ℝ) ≃L[ℝ] (V × E m) :=
  realProductCoordinateBasis exceptionalWallComplexToReal.symm (fermatPowerRealCoordinateEquiv m)

/-- A genuine smooth Riemannian metric on the constructed manifold
of complex dimension 3 + m. -/
abbrev NormalizationFermatSmoothRiemannianMetric (m : ℕ) :=
  ContMDiffRiemannianMetric (R m) ∞ (V × E m) (TangentSpace (M := X m) (R m))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every product of the actual complex normalization with a finite
Fermat power admits a smooth native Riemannian metric of everywhere
positive scalar curvature, including the zero power. -/
theorem normalizationFermatPower_exists_nativePSC (m : ℕ) :
    ∃ g : NormalizationFermatSmoothRiemannianMetric m,
      ∀ (p : X m) (x : J ⊕ L m → ℝ),
        normalizationFermatNativeCoordinateBasis m x ∈ (chartAt (V × E m) p).target →
        positiveSmoothCoordinateMetricAt
          (riemannianMetricCoordinateMatrix g p (normalizationFermatNativeCoordinateBasis m)) x := by
  obtain ⟨g,hg⟩ := normalizationFermatProduct_exists_riemannianScalarPositive
  let k := productSelfRiemannianMetric g (fermatPowerSmoothRiemannianMetric m)
  let a := exceptionalWallComplexToReal.symm
  let b := fermatPowerRealCoordinateEquiv m
  let c := normalizationFermatNativeCoordinateBasis m
  refine ⟨k,fun p x hx => ?_⟩
  have hM : a (firstCoordinateProjection x) ∈ (chartAt V p.1).target := hx.1
  have hF : b (secondCoordinateProjection x) ∈ (chartAt (E m) p.2).target := hx.2
  refine ⟨riemannianMetricCoordinateMatrix_posDef k p c x hx,
    fun i j => riemannianMetricCoordinateMatrix_contDiffAt k p c x hx i j,?_⟩
  have hEq : riemannianMetricCoordinateMatrix k p c =
      riemannianProductMetricCoordinateMatrix g (fermatPowerSmoothRiemannianMetric m) p a b :=
    funext (fun y => productSelfRiemannianMetric_coordinateMatrix g
      (fermatPowerSmoothRiemannianMetric m) p a b y)
  rw [hEq]
  exact hg m p.1 p.2 x hM hF

end

end Uniruledness.AbelianCover
