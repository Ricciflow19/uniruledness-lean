import Uniruledness.AbelianCover.NormalizationFermatMainTheorem
import Uniruledness.AbelianCover.NormalizationComplexSimplyConnectedConclusion
import Uniruledness.AbelianCover.NormalizationRealRiemannianNonspin
import Uniruledness.AbelianCover.NormalizationKahlerScalarObstruction
import Uniruledness.AbelianCover.NormalizationKahlerNativeScalar
import Uniruledness.AbelianCover.NormalizationNativeKahlerMetricObstruction

/-!
# The sharper topological theorem for the threefold
-/

namespace Uniruledness.AbelianCover

open Bundle CliffordAlgebra Matrix Module Set Topology
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace Manifold Matrix.Norms.Elementwise

noncomputable section

universe u

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev I := Fin 3 × Fin 2
private abbrev E := I → ℝ
private abbrev Q := exceptionalWallQuadraticForm

local instance coreCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance coreSmooth : IsManifold 𝓘(ℝ,V) ω Z := normalizationComplexPoints_isRealManifold

private abbrev Metric := ContinuousRiemannianMetric V (TangentSpace (M := Z) (𝓘(ℝ,V)))
private abbrev c (p : Z) := chartAt V p
private abbrev A := holomorphicAtlasDerivative c

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- The actual complex threefold is simply connected, has no compatible
Spin covering for any native real metric, admits a native PSC metric,
and every Kähler metric has negative real Ricci trace at some point. -/
structure NormalizationCoreTopologicalCounterexample : Prop where
  simplyConnected : SimplyConnectedSpace Z
  nativePSC :
    ∃ g : NormalizationSmoothRiemannianMetric, ∀ (p : Z) (x : I → ℝ),
      exceptionalWallComplexToReal.symm x ∈ (chartAt V p).target →
      positiveSmoothCoordinateMetricAt (riemannianMetricCoordinateMatrix g p exceptionalWallComplexToReal.symm) x
  nonspin : ∀ (g : Metric) {Lift : Type u} [TopologicalSpace Lift]
    (p : Lift → NormalizationRealOrientedFrames g), IsCoveringMap p → Function.Surjective p →
    letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
    ¬ ∃ d : C(NormalizationAmbientSpinPairs normalizationRealOrientedFrameBase p, CliffordAlgebra Q),
      ∃ hSpin : ∀ s, d s ∈ spinGroup Q,
        ∀ s (v : E), normalizationRealOrientedFrameLinear (p s.val.2)
          (cliffordSpinLinearAction Q exceptionalWallCliffordVector_injective ⟨d s, hSpin s⟩ v) =
            normalizationRealOrientedFrameLinear (p s.val.1) v
  kahlerNegativePoint :
    ∀ (H : Z → V → Matrix (Fin 3) (Fin 3) ℂ) (η : closedChartTwoForms c A)
      (hH : ∀ i : Z, ContDiffOn ℝ 2 (H i) (c i).target)
      (hHPos : ∀ i : Z, ∀ y ∈ (c i).target, (H i y).PosDef)
      (hAssoc : ∀ i : Z, ∀ x : V, x ∈ (c i).target → ∀ j l : Fin 3, ∀ a v : ℂ,
        η.val i x ![Pi.single j a, Pi.single l v] = (star a * H i x j l * v).im),
      ∃ q : Z, ∃ hq : c q q ∈ (c q).target,
        let x := c q q
        let R := localComplexConnectionCurvature (kahlerCoordinateMatrixConnection (H q)) x
        letI : NormedAddCommGroup V := (H q x).toNormedAddCommGroup (hHPos q x hq)
        letI : SeminormedAddCommGroup V := (H q x).toSeminormedAddCommGroup (hHPos q x hq).posSemidef
        letI : InnerProductSpace ℂ V := (H q x).toInnerProductSpace (hHPos q x hq).posSemidef
        letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
        ∀ b : OrthonormalBasis (Fin 3) ℂ V,
          (∑ a : Fin 3 × Fin 2, kahlerRealRicciContraction b (fun u v => (R u v).mulVecLin)
            (kahlerRealOrthonormalFrame b a) (kahlerRealOrthonormalFrame b a)) < 0
  kahlerNativeNegativePoint :
    ∀ (H : Z → V → Matrix (Fin 3) (Fin 3) ℂ) (η : closedChartTwoForms c A)
      (hH : ∀ i : Z, ContDiffOn ℝ 2 (H i) (c i).target)
      (hHPos : ∀ i : Z, ∀ y ∈ (c i).target, (H i y).PosDef)
      (hAssoc : ∀ i : Z, ∀ x : V, x ∈ (c i).target → ∀ j l : Fin 3, ∀ a v : ℂ,
        η.val i x ![Pi.single j a, Pi.single l v] = (star a * H i x j l * v).im)
      (D : E ≃L[ℝ] V),
      ∃ q : Z, ∃ hq : c q q ∈ (c q).target,
        let x := c q q
        let g := kahlerRealCoordinateMetric D (H q)
        coordinateScalarCurvature g (coordinateChristoffel g) (D.symm x) < 0
  kahlerNativeMetricObstruction :
    ∀ (η : closedChartTwoForms c A), η ∈ realOneOneChartForms c A →
      (∀ i x, x ∈ (c i).target → PositiveOnComplexLines (η.val i x)) →
      ∀ D : E ≃L[ℝ] V,
        let H (p : Z) (x : V) := hermitianMatrixFromKahlerForm (η.val p x)
        ∃ G : NormalizationSmoothRiemannianMetric,
          (∀ p y, D y ∈ (c p).target → riemannianMetricCoordinateMatrix G p D y = kahlerRealCoordinateMetric D (H p) y) ∧
          ∃ q : Z, ∃ y : E, D y ∈ (c q).target ∧
            let g := riemannianMetricCoordinateMatrix G q D
            coordinateScalarCurvature g (coordinateChristoffel g) y < 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- The sharper topological conclusion on the same threefold. -/
theorem normalizationCoreTopologicalCounterexample : NormalizationCoreTopologicalCounterexample where
  simplyConnected := normalizationComplexPoints_simplyConnected
  nativePSC := normalization_exists_nativePSC
  nonspin := normalizationRealPoints_nonspin
  kahlerNegativePoint := normalizationKahlerScalar_exists_negative_point
  kahlerNativeNegativePoint := normalizationKahlerNativeScalar_exists_negative_point
  kahlerNativeMetricObstruction := normalization_nativeKahlerMetric_negativeScalarPoint

/-- The threefold is the zero-power case of the higher-dimensional theorem
and simultaneously has the stronger topological properties. -/
theorem normalization_core_counterexample :
    NormalizationFermatCounterexample 0 ∧ NormalizationCoreTopologicalCounterexample :=
  ⟨normalizationFermatCounterexample 0,normalizationCoreTopologicalCounterexample⟩

end

end Uniruledness.AbelianCover
