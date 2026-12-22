import Uniruledness.AbelianCover.NormalizationNativePSC

namespace Uniruledness.AbelianCover

open Bundle Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev I := Fin 3 × Fin 2

local instance scalarPositiveNativeCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance scalarPositiveNativeSmooth : IsManifold 𝓘(ℝ,V) ω Z := normalizationComplexPoints_isRealManifold

private theorem exists_scalarPositive_of_exists_positiveSmooth
    {M X J : Type*} [Fintype J] [DecidableEq J]
    (G : M → X → (J → ℝ) → Matrix J J ℝ) (Target : X → (J → ℝ) → Prop)
    (h : ∃ g, ∀ p x, Target p x → positiveSmoothCoordinateMetricAt (G g p) x) :
    ∃ g, ∀ p x, Target p x → 0 < coordinateScalarCurvature (G g p) (coordinateChristoffel (G g p)) x := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g,fun p x hx => (hg p x hx).2.2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- The scalar-curvature conclusion of the genuine native metric. -/
theorem normalization_exists_nativePSC_scalarPositive :
    ∃ g : NormalizationSmoothRiemannianMetric, ∀ (p : Z) (x : I → ℝ),
      exceptionalWallComplexToReal.symm x ∈ (chartAt V p).target →
      let G := riemannianMetricCoordinateMatrix g p exceptionalWallComplexToReal.symm
      0 < coordinateScalarCurvature G (coordinateChristoffel G) x := by
  exact exists_scalarPositive_of_exists_positiveSmooth
    (M := NormalizationSmoothRiemannianMetric) (X := Z) (J := I)
    (fun g p => riemannianMetricCoordinateMatrix g p exceptionalWallComplexToReal.symm)
    (fun p x => exceptionalWallComplexToReal.symm x ∈ (chartAt V p).target)
    normalization_exists_nativePSC

end

end Uniruledness.AbelianCover
