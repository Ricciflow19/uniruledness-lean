import Uniruledness.AbelianCover.NormalizationOddTangentSphere
import Uniruledness.AbelianCover.HeightCollarCentralLevelDiffeomorph
import Uniruledness.AbelianCover.NormalizationMorseCoreNormalGenerators
import Uniruledness.AbelianCover.RealLinearManifoldModel

/-! On the actual incoming normalized regular level, the exceptional
wall tangent obstruction is preserved by the height collar. -/

namespace Uniruledness.AbelianCover

open Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev K := 𝓘(ℝ, V)
private abbrev E₆ := EuclideanSpace ℝ (Fin 6)
private abbrev C₆ := 𝓘(ℝ, E₆)

local instance normalizationMarkedOddCharts : ChartedSpace V Z :=
  normalizationComplexAnalyticChartedSpace
local instance normalizationMarkedOddSmooth : IsManifold K ω Z :=
  normalizationComplexPoints_isRealManifold

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {f : M → ℝ} {a : ℝ}

set_option maxHeartbeats 6000000 in
/-- The normalization collar supplies both simple connectivity and
the odd tangent sphere on the native Euclidean marked level. -/
theorem normalization_marked_level_has_unframed_tangent_sphere
    (C : HeightProductCollar 𝓘(ℝ, I → ℝ) K (P := Z) f a)
    (A : RegularLevelAtlas (I := I) f a 6)
    (hCompact : IsCompact {x | f x = a}) :
    let X := {x : M // f x = a}
    letI := A.chartedSpace
    letI := realLinearChartedSpace (M := X) (EuclideanSpace.equiv (Fin 6) ℝ).symm
    SimplyConnectedSpace X ∧ HasUnframedTangentSphere (V := E₆) (W := X) NormalizationTangentFrameIndex := by
  let X := {x : M // f x = a}
  let := A.chartedSpace
  let := A.isManifold
  let L := (EuclideanSpace.equiv (Fin 6) ℝ).symm
  let := realLinearChartedSpace (M := X) L
  let := realLinearChartedSpace_isManifold (M := X) (n := ∞) L
  let : CompactSpace X := isCompact_iff_compactSpace.mp hCompact
  let D := diffeomorphToRealLinearChartedSpace (M := X) (n := ∞) L
  let T := (C.centralLevelDiffeomorph A).trans D
  have hSC : SimplyConnectedSpace X :=
    C.centralLevelHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mp normalizationComplexPoints_simplyConnected
  exact ⟨hSC, normalization_diffeomorphic_mark_has_unframed_tangent_sphere T⟩

end

end Uniruledness.AbelianCover
