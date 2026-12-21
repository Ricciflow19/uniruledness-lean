import Uniruledness.AbelianCover.NormalizationProjectiveKahlerExistence
import Uniruledness.AbelianCover.NormalizationKahlerScalarObstruction
import Uniruledness.AbelianCover.HermitianMatrixFromKahlerForm

/-!
# The full real bidegree-one dimension of the actual normalization
-/

namespace Uniruledness.AbelianCover

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
local instance dimensionCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
private abbrev c (i : Z) := chartAt V i
private abbrev A := holomorphicAtlasDerivative c

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- The constructed threefold has a 29-dimensional real space of closed
(1,1) de Rham classes. The needed positive Hermitian metric is supplied
by the actual projective embedding. -/
theorem normalizationOneOne_finrank_eq_unconditional :
    Module.finrank ℝ (realOneOneChartClasses c A) = 29 := by
  obtain ⟨η,hJ,hPos⟩ := normalizationComplexPoints_exists_positiveClosedOneOneForm
  let H (i : Z) (x : V) := hermitianMatrixFromKahlerForm (η.val i x)
  exact normalizationOneOne_finrank_eq H η
    (fun i x hx => hermitianMatrixFromKahlerForm_posDef _ (hJ i x hx) (hPos i x hx))
    (fun i x hx => hermitianMatrixFromKahlerForm_assoc _ (hJ i x hx))

end

end Uniruledness.AbelianCover
