import Uniruledness.AbelianCover.NormalizationResolvedFillingSurgeryState
import Uniruledness.AbelianCover.NormalizationPSCFromOrientedFilling

/-!
# Native positive scalar curvature on the actual complex normalization
-/

namespace Uniruledness.AbelianCover

open Bundle Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev J := Fin 3 × Fin 2

local instance normalizationNativePSCFinalCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance normalizationNativePSCFinalSmooth : IsManifold 𝓘(ℝ,V) ω Z := normalizationComplexPoints_isRealManifold

/-- The actual compact smooth complex normalization admits a genuine
smooth Riemannian metric whose scalar curvature is positive everywhere
in its original native analytic coordinates. -/
theorem normalization_exists_nativePSC :
    ∃ g : NormalizationSmoothRiemannianMetric, ∀ (p : Z) (x : J → ℝ),
      exceptionalWallComplexToReal.symm x ∈ (chartAt V p).target →
      positiveSmoothCoordinateMetricAt (riemannianMetricCoordinateMatrix g p exceptionalWallComplexToReal.symm) x := by
  obtain ⟨C,hOrient,hCover⟩ := normalizationResolvedFilling_exists_orientedCircleState
  exact normalization_exists_nativePSC_of_oriented_filling C hOrient hCover

end

end Uniruledness.AbelianCover
