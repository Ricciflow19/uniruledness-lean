import Uniruledness.AbelianCover.NativeKahlerMetricFromScalarPoint
import Uniruledness.AbelianCover.KahlerMetricHermitianCoordinateForm
import Uniruledness.AbelianCover.NormalizationKahlerNativeScalar
import Uniruledness.AbelianCover.NormalizationFermatRiemannianPositivity
import Uniruledness.AbelianCover.CoordinateMetricGerms

/-!
# The genuine Kähler metrics on the original threefold have negative scalar points
-/

namespace Uniruledness.AbelianCover

open Bundle ContinuousAlternatingMap Filter Matrix Set
open scoped BigOperators ComplexOrder ContDiff Manifold Matrix.Norms.Elementwise Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev R := Fin 3 × Fin 2 → ℝ
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

local instance coreNativeKahlerObstructionCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance coreNativeKahlerObstructionAnalytic : IsManifold 𝓘(ℝ,V) ω Z := normalizationComplexPoints_isRealManifold
local instance coreNativeKahlerObstructionSmooth : IsManifold 𝓘(ℝ,V) ∞ Z := IsManifold.of_le (n := ω) le_top
private abbrev c (p : Z) := chartAt V p
private abbrev A := holomorphicAtlasDerivative c

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every positive closed real (1,1) form on the original simply
connected nonspin example determines a genuine smooth metric on its
native tangent bundle with a negative scalar curvature at a point. -/
theorem normalization_nativeKahlerMetric_negativeScalarPoint
    (η : closedChartTwoForms c A) (hJ : η ∈ realOneOneChartForms c A)
    (hP : ∀ i x, x ∈ (c i).target → PositiveOnComplexLines (η.val i x))
    (D : R ≃L[ℝ] V) :
    let H (p : Z) (x : V) := hermitianMatrixFromKahlerForm (η.val p x)
    ∃ G : NormalizationSmoothRiemannianMetric,
      (∀ p y, D y ∈ (c p).target → riemannianMetricCoordinateMatrix G p D y = kahlerRealCoordinateMetric D (H p) y) ∧
      ∃ q : Z, ∃ y : R, D y ∈ (c q).target ∧
        let g := riemannianMetricCoordinateMatrix G q D
        coordinateScalarCurvature g (coordinateChristoffel g) y < 0 := by
  let H (p : Z) (x : V) := hermitianMatrixFromKahlerForm (η.val p x)
  have hH (p : Z) : ContDiffOn ℝ 2 (H p) (c p).target :=
    hermitianMatrixFromKahlerForm_contDiffOn
      ((smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) p).of_le (by simp))
  have hPos (i : Z) (x : V) (hx : x ∈ (c i).target) : (H i x).PosDef :=
    hermitianMatrixFromKahlerForm_posDef _ (hJ i x hx) (hP i x hx)
  have hAssoc (i : Z) (x : V) (hx : x ∈ (c i).target) :=
    hermitianMatrixFromKahlerForm_assoc (η.val i x) (hJ i x hx)
  exact nativeKahlerMetric_negative_of_scalarPoint normalizationComplexPoints_chartTransition_analyticAt η hJ hP D H
    (fun i x hx u v => kahlerMetricBilinearFormMap_eq_hermitianRealPair (H i x) (η.val i x) (hAssoc i x hx) u v)
    (normalizationKahlerNativeScalar_exists_negative_point H η hH hPos hAssoc D)

end

end Uniruledness.AbelianCover
