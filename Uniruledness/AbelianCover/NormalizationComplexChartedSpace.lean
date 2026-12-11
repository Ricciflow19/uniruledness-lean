import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ChartedSpace
import Uniruledness.AbelianCover.NormalizationComplexCubicTopology

/-!
# A topological atlas on the complex normalization
-/

namespace Uniruledness.AbelianCover

open Set

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- The open transverse cubic charts give the normalization a charted
space structure modeled on complex three-space. -/
def normalizationComplexChartedSpace : ChartedSpace V normalizationComplexPoints where
  atlas := range fun q => (normalizationComplexPoint_has_openChart q).choose
  chartAt q := (normalizationComplexPoint_has_openChart q).choose
  mem_chart_source q := (normalizationComplexPoint_has_openChart q).choose_spec
  chart_mem_atlas q := mem_range_self q

theorem normalizationComplexPoints_locallyPathConnectedSpace :
    LocallyPathConnectedSpace normalizationComplexPoints := by
  letI : ChartedSpace V normalizationComplexPoints := normalizationComplexChartedSpace
  exact ChartedSpace.locallyPathConnectedSpace (H := V) (M := normalizationComplexPoints)

theorem normalizationComplexPoints_secondCountable : SecondCountableTopology normalizationComplexPoints := by
  letI : ChartedSpace V normalizationComplexPoints := normalizationComplexChartedSpace
  exact ChartedSpace.secondCountable_of_sigmaCompact (H := V) (M := normalizationComplexPoints)

end

end Uniruledness.AbelianCover
