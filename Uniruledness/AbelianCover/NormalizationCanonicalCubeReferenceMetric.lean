import Uniruledness.AbelianCover.CanonicalCubeReferenceMetric
import Uniruledness.AbelianCover.NormalizationKahlerIntegralPartition

/-!
# A smooth reference metric for the actual normalization canonical cube
-/

namespace Uniruledness.AbelianCover

open scoped ContDiff LinearAlgebra.Projectivization Manifold

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance normalizationReference_projectiveHausdorff (I : Type) [Fintype I] :
    T2Space (ℙ ℂ (I → ℂ)) := Uniruledness.AppendixA.complexProjectivization_t2Space I

local instance normalizationReference_charted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

local instance normalizationReference_realAnalytic : IsManifold (𝓘(ℝ, V)) ω Z :=
  normalizationComplexPoints_isRealManifold

local instance normalizationReference_realSmooth : IsManifold (𝓘(ℝ, V)) ∞ Z :=
  IsManifold.of_le (n := ω) le_top

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each natural tensor power of the normalization's canonical line
admits a smooth positive reference metric. -/
theorem normalizationComplexPoints_exists_smoothCanonicalPowerReferenceDensity (r : ℕ) :
    ∃ q : Z → V → ℝ, (∀ i, ContDiffOn ℝ ∞ (q i) (chartAt V i).target) ∧
      (∀ i x, x ∈ (chartAt V i).target → 0 < q i x) ∧
      ∀ i j x, x ∈ (chartAt V i).source → x ∈ (chartAt V j).source →
        q i (chartAt V i x) = q j (chartAt V j x) * Complex.normSq
          (((complexChartTransitionMatrix ((chartAt V i).symm.trans (chartAt V j)) (chartAt V i x)).det⁻¹) ^ r) :=
  exists_smoothCanonicalPowerReferenceDensity r normalizationComplexPoints_chartTransition_analyticAt

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reference density in the scalar integral formula exists on
the normalization and is smooth on all of its analytic charts. -/
theorem normalizationComplexPoints_exists_smoothCanonicalCubeReferenceDensity :
    ∃ q : Z → V → ℝ, (∀ i, ContDiffOn ℝ ∞ (q i) (chartAt V i).target) ∧
      (∀ i x, x ∈ (chartAt V i).target → 0 < q i x) ∧
      ∀ i j x, x ∈ (chartAt V i).source → x ∈ (chartAt V j).source →
        q i (chartAt V i x) = q j (chartAt V j x) * Complex.normSq
          (((complexChartTransitionMatrix ((chartAt V i).symm.trans (chartAt V j)) (chartAt V i x)).det⁻¹) ^ 3) :=
  exists_smoothCanonicalCubeReferenceDensity normalizationComplexPoints_chartTransition_analyticAt

end

end Uniruledness.AbelianCover
