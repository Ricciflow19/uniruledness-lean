import Uniruledness.AbelianCover.RoundMorseBandPresentation
import Uniruledness.AbelianCover.LinearModelMetricPullback
import Uniruledness.AbelianCover.NormalizationFermatRiemannianPositivity
import Uniruledness.AbelianCover.NormalizationOrientedAtlas

/-! The Morse presentation criterion in the native coordinates of the actual normalization. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev J := Fin 3 × Fin 2
private abbrev Coord := Fin 6 → ℝ

local instance normalizationMorse_sourceCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance normalizationMorse_sourceSmooth : IsManifold 𝓘(ℝ, V) ω Z := normalizationComplexPoints_isRealManifold

/-- The real coordinate identification used by Morse presentations of the normalization. -/
def normalizationMorseRealBasis : Coord ≃L[ℝ] V :=
  let σ : Fin 6 ≃ J := Fintype.equivOfCardEq (by decide)
  let L : Coord ≃ₗ[ℝ] (J → ℝ) := LinearEquiv.piCongrLeft ℝ (fun _ : J => ℝ) σ
  L.toContinuousLinearEquiv.trans exceptionalWallComplexToReal.symm

/-- The six-coordinate atlas used by the Morse presentation is
positively oriented. -/
theorem normalizationMorse_positiveJacobianAtlas :
    letI := realLinearChartedSpace (M := Z) normalizationMorseRealBasis.symm
    PositiveJacobianAtlas 𝓘(ℝ, Coord) Z :=
  positiveJacobianAtlas_realLinearChartedSpace normalizationComplexPoints_positiveJacobianAtlas
    normalizationMorseRealBasis.symm

/-- A compact Morse band presentation of the real six-manifold
underlying the paper's normalization. -/
def NormalizationRoundMorsePresentation : Type 1 :=
  letI := realLinearChartedSpace (M := Z) normalizationMorseRealBasis.symm
  RoundMorseBandPresentation 6 Z

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Such a presentation supplies the native PSC metric on the actual
normalization, in the coordinate bases used for its product metrics. -/
theorem normalization_exists_nativePSC_of_roundMorsePresentation
    (W : NormalizationRoundMorsePresentation) :
    ∃ g : NormalizationSmoothRiemannianMetric, ∀ (p : Z) (x : J → ℝ),
      exceptionalWallComplexToReal.symm x ∈ (chartAt V p).target →
      positiveSmoothCoordinateMetricAt (riemannianMetricCoordinateMatrix g p exceptionalWallComplexToReal.symm) x := by
  let A := exceptionalWallComplexToReal.symm
  let R := normalizationMorseRealBasis
  let : ChartedSpace Coord Z := realLinearChartedSpace (M := Z) R.symm
  let : IsManifold 𝓘(ℝ, Coord) ∞ Z := realLinearChartedSpace_isManifold (M := Z) (n := ∞) R.symm
  obtain ⟨G, hG⟩ := RoundMorseBandPresentation.exists_pscMetric (show RoundMorseBandPresentation 6 Z from W) (by decide)
  obtain ⟨g, hMat⟩ := exists_nativeMetric_of_linearModelMetric R G
  refine ⟨g, ?_⟩
  -- Compare the chosen six-coordinate basis with the basis indexed by the
  -- real and imaginary components of the three complex coordinates.
  let L := A.trans R.symm
  intro p x hx
  let c := chartAt V p
  let c' := chartAt Coord p
  let y := L x
  have hAy : R y = A x := R.apply_symm_apply _
  have hy : y ∈ c'.target := by
    change y ∈ (realLinearModelChart R.symm c).target
    rw [realLinearModelChart_target]
    change R y ∈ c.target
    rwa [hAy]
  let q := c'.symm y
  have hq : q ∈ c'.source := c'.map_target hy
  have hPos := riemannianMetricCoordinateMatrix_positive_chart_independent G q p q (mem_chart_source _ _) hq (hG q)
  change positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G p) (c' q) at hPos
  rw [c'.right_inv hy] at hPos
  have hGerm : riemannianMetricCoordinateMatrix g p R =ᶠ[𝓝 y] riemannianPreferredChartMatrix G p :=
    (c'.open_target.eventually_mem hy).mono fun z hz => by
      change z ∈ (realLinearModelChart R.symm c).target at hz
      rw [realLinearModelChart_target] at hz
      exact hMat p z hz
  have hReal := (positiveSmoothCoordinateMetricAt_congr hGerm).mpr hPos
  have hPull := positiveSmoothCoordinateMetricAt_pullback (riemannianMetricCoordinateMatrix g p R) L x L
    L.hasFDerivAt L.contDiff.contDiffAt hReal (by
      have hU : ∀ᶠ z in 𝓝 y, R z ∈ c.target :=
        (c'.open_target.eventually_mem hy).mono fun z hz => by
          change z ∈ (realLinearModelChart R.symm c).target at hz
          rw [realLinearModelChart_target] at hz
          exact hz
      filter_upwards [hU] with z hz i j
      have hPD := riemannianMetricCoordinateMatrix_posDef g p R z hz
      simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hPD.isHermitian.eq j) i)
  apply (positiveSmoothCoordinateMetricAt_congr (x := x)
    (g := coordinateMetricPullback (riemannianMetricCoordinateMatrix g p R) L)
    (h := riemannianMetricCoordinateMatrix g p A) ?_).mp hPull
  apply Filter.Eventually.of_forall
  intro z
  ext i j
  rw [coordinateMetricPullback_apply, L.hasFDerivAt.fderiv, riemannianMetricCoordinateMatrix_pair,
    riemannianMetricCoordinateMatrix_apply]
  have hL (w : J → ℝ) : R (L w) = A w := R.apply_symm_apply _
  simp only [ContinuousLinearEquiv.coe_coe, hL]


end

end Uniruledness.AbelianCover
