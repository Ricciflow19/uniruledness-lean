import Uniruledness.AbelianCover.NormalizationKahlerScalarObstruction
import Uniruledness.AbelianCover.KahlerAtlasScalarNegativePoint

/-!
# The native scalar curvature obstruction on the original threefold
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Filter Matrix
open scoped ComplexOrder ContDiff InnerProductSpace Matrix.Norms.Elementwise Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev E := Fin 3 × Fin 2 → ℝ
local instance nativeScalarThreefoldCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
private abbrev c (p : Z) := chartAt V p
private abbrev A := holomorphicAtlasDerivative c

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
/-- In any real linear coordinates, the Levi–Civita scalar curvature of
every Kähler metric on the original threefold is negative somewhere. -/
theorem normalizationKahlerNativeScalar_exists_negative_point
    (H : Z → V → Matrix (Fin 3) (Fin 3) ℂ) (η : closedChartTwoForms c A)
    (hH : ∀ i : Z, ContDiffOn ℝ 2 (H i) (c i).target)
    (hPos : ∀ i : Z, ∀ y ∈ (c i).target, (H i y).PosDef)
    (hAssoc : ∀ i : Z, ∀ x : V, x ∈ (c i).target → ∀ j l : Fin 3, ∀ a v : ℂ,
      η.val i x ![Pi.single j a, Pi.single l v] = (star a * H i x j l * v).im)
    (D : E ≃L[ℝ] V) :
    ∃ q : Z, ∃ hq : c q q ∈ (c q).target,
      let x := c q q
      let g := kahlerRealCoordinateMetric D (H q)
      coordinateScalarCurvature g (coordinateChristoffel g) (D.symm x) < 0 :=
  kahlerAtlasScalar_exists_negative_of_trace c A H η hH hPos hAssoc D
    (normalizationKahlerScalar_exists_negative_point H η hH hPos hAssoc)

end

end Uniruledness.AbelianCover
