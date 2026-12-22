import Uniruledness.AbelianCover.NormalizationScalarPositive

/-!
# A single native positive-scalar-curvature metric induces PSC on every product
-/

namespace Uniruledness.AbelianCover

open Bundle Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev T (m : ℕ) := Fin m → fermatProjectiveComplexCurve
private abbrev E (m : ℕ) := Fin m → ℂ
private abbrev I := Fin 3 × Fin 2
private abbrev J (m : ℕ) := Fin m × Fin 2

local instance productPSCNativeCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance productPSCNativeSmooth : IsManifold 𝓘(ℝ,V) ω Z := normalizationComplexPoints_isRealManifold
local instance productPSCFermatCharts (m : ℕ) : ChartedSpace (E m) (T m) := fermatPowerChartedSpace m
local instance productPSCFermatSmooth (m : ℕ) : IsManifold 𝓘(ℝ,E m) ω (T m) := fermatPower_isManifold m ℝ

private theorem exists_all_products_of_exists_base
    {G X A : Type*} {Y B : ℕ → Type*}
    (first : ∀ m, B m → A) (S : X → A → Prop) (U : ∀ m, Y m → B m → Prop)
    (R : G → X → A → Prop) (P : G → ∀ m, X → Y m → B m → Prop)
    (h : ∃ g, ∀ p x, S p x → R g p x)
    (lift : ∀ g m p q x, S p (first m x) → U m q x → R g p (first m x) → P g m p q x) :
    ∃ g, ∀ m p q x, S p (first m x) → U m q x → P g m p q x := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g,fun m p q x hZ hF => lift g m p q x hZ hF (hg p (first m x) hZ)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- One positive-scalar-curvature native metric on the actual complex
normalization gives the required positive scalar curvature in the
actual product metric on every finite Fermat power. -/
theorem normalizationFermatProduct_exists_riemannianScalarPositive :
    ∃ g : NormalizationSmoothRiemannianMetric,
      ∀ (m : ℕ) (p : Z) (q : T m) (x : I ⊕ J m → ℝ),
        exceptionalWallComplexToReal.symm (firstCoordinateProjection x) ∈ (chartAt V p).target →
        fermatPowerRealCoordinateEquiv m (secondCoordinateProjection x) ∈ (chartAt (E m) q).target →
        let P := riemannianProductMetricCoordinateMatrix g (fermatPowerSmoothRiemannianMetric m)
          (p,q) exceptionalWallComplexToReal.symm (fermatPowerRealCoordinateEquiv m)
        0 < coordinateScalarCurvature P (coordinateChristoffel P) x := by
  exact exists_all_products_of_exists_base
    (G := NormalizationSmoothRiemannianMetric) (X := Z) (A := I → ℝ)
    (Y := T) (B := fun m => I ⊕ J m → ℝ)
    (fun _ x => firstCoordinateProjection x)
    (fun p x => exceptionalWallComplexToReal.symm x ∈ (chartAt V p).target)
    (fun m q x => fermatPowerRealCoordinateEquiv m (secondCoordinateProjection x) ∈ (chartAt (E m) q).target)
    (fun g p x => let G := riemannianMetricCoordinateMatrix g p exceptionalWallComplexToReal.symm
      0 < coordinateScalarCurvature G (coordinateChristoffel G) x)
    (fun g m p q x =>
      let P := riemannianProductMetricCoordinateMatrix g (fermatPowerSmoothRiemannianMetric m)
        (p,q) exceptionalWallComplexToReal.symm (fermatPowerRealCoordinateEquiv m)
      0 < coordinateScalarCurvature P (coordinateChristoffel P) x)
    normalization_exists_nativePSC_scalarPositive
    (fun g m => @normalizationFermatProduct_riemannianScalarPositive m g)

end

end Uniruledness.AbelianCover
