import Uniruledness.AbelianCover.NormalizationPSCFromTwoConnectedFilling
import Uniruledness.AbelianCover.NormalizationNativePSCFromRealModel
import Uniruledness.AbelianCover.NormalizationPuncturedFillingMorseHeight

/-! A compact connected oriented collared filling of the actual
normalization implies the native positive-scalar-curvature metric. -/

namespace Uniruledness.AbelianCover

open Bundle Function Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev J := Fin 3 × Fin 2
private abbrev A := 𝓡∂ 7

local instance normalizationOrientedFillingPSCCharts : ChartedSpace V Z :=
  normalizationComplexAnalyticChartedSpace
local instance normalizationOrientedFillingPSCSmooth : IsManifold 𝓘(ℝ, V) ω Z :=
  normalizationComplexPoints_isRealManifold

variable {B : Type} [TopologicalSpace B] [CompactSpace B]

set_option maxHeartbeats 6500000 in
/-- Starting from a compact oriented connected filling with the
entire boundary marked by the normalization, the interior
surgeries and the subsequent low-index cancellation construct
a native positive-scalar-curvature metric on the normalization. -/
theorem normalization_exists_nativePSC_of_oriented_filling
    (C : CollaredNormalizationCircleState B)
    (hOrient : PositiveJacobianAtlas A C.carrier)
    (hCover : A.boundary C.carrier ⊆ range C.toCollaredNormalizationManifold.incoming) :
    ∃ g : NormalizationSmoothRiemannianMetric, ∀ (p : Z) (x : J → ℝ),
      exceptionalWallComplexToReal.symm x ∈ (chartAt V p).target →
      positiveSmoothCoordinateMetricAt (riemannianMetricCoordinateMatrix g p exceptionalWallComplexToReal.symm) x := by
  obtain ⟨C', h₂, hO, hC, ⟨p⟩⟩ := exists_oriented_normalization_twoConnected_filling C hOrient hCover
  exact normalization_exists_nativePSC_of_realModelPSC
    (normalization_exists_realModelPSC_of_twoConnected_filling C' h₂ hC p hO)

end

end Uniruledness.AbelianCover
