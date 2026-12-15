import Uniruledness.AbelianCover.PSCMorseHessian

/-! A compact Morse presentation sufficient for transporting a round
metric to a closed manifold. -/

namespace Uniruledness.AbelianCover

open Bundle Function Metric Set
open scoped ContDiff Manifold

noncomputable section

private abbrev Coord (d : ℕ) := Fin d → ℝ
private abbrev Model (d : ℕ) := 𝓘(ℝ, Coord d)
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A height function on an ambient smooth manifold presenting the
target as the upper level of a compact band. The lower level is a
sphere, and the critical Hessians have the signatures for PSC surgery. -/
structure RoundMorseBandPresentation (d : ℕ) (P : Type) [TopologicalSpace P]
    [ChartedSpace (Coord d) P] where
  ambient : Type
  [topology : TopologicalSpace ambient]
  [hausdorff : T2Space ambient]
  [sigmaCompact : SigmaCompactSpace ambient]
  [charts : ChartedSpace (Coord (d + 1)) ambient]
  [smoothAmbient : IsManifold (Model (d + 1)) ∞ ambient]
  height : ambient → ℝ
  smoothHeight : ContMDiff (Model (d + 1)) 𝓘(ℝ, ℝ) ∞ height
  l : ℝ
  u : ℝ
  a : ℝ
  b : ℝ
  lower_inside : a ∈ Ioo l u
  upper_inside : b ∈ Ioo l u
  increasing : a < b
  compactBand : IsCompact (height ⁻¹' Icc l u)
  distinctCriticalValues :
    InjOn height {p | height p ∈ Icc l u ∧ mfderiv (Model (d + 1)) 𝓘(ℝ, ℝ) height p = 0}
  admissibleHessian : ∀ p, height p ∈ Icc l u → mfderiv (Model (d + 1)) 𝓘(ℝ, ℝ) height p = 0 →
    HasAdmissiblePSCMorseHessian (I := Fin (d + 1)) height p
  regularLower : ∀ p, height p = a → mfderiv (Model (d + 1)) 𝓘(ℝ, ℝ) height p ≠ 0
  regularUpper : ∀ p, height p = b → mfderiv (Model (d + 1)) 𝓘(ℝ, ℝ) height p ≠ 0
  atlasLower : RegularLevelAtlas (I := Fin (d + 1)) height a d
  atlasUpper : RegularLevelAtlas (I := Fin (d + 1)) height b d
  roundLower :
    letI := atlasLower.chartedSpace
    {x // height x = a} ≃ₘ^∞⟮Model d, 𝓡 d⟯ sphere (0 : Euc (d + 1)) 1
  identifyUpper :
    letI := atlasUpper.chartedSpace
    P ≃ₘ^∞⟮Model d, Model d⟯ {x // height x = b}

variable {d : ℕ} {P : Type} [TopologicalSpace P] [ChartedSpace (Coord d) P] [IsManifold (Model d) ∞ P]

/-- A round Morse band presentation supplies a PSC metric on its
actual target manifold. -/
theorem RoundMorseBandPresentation.exists_pscMetric (W : RoundMorseBandPresentation d P) (hd : 1 < d) :
    ∃ G : ContMDiffRiemannianMetric (Model d) ∞ (Coord d) (TangentSpace (M := P) (Model d)), ∀ x,
      positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (Coord d) x x) := by
  let := W.topology
  let := W.hausdorff
  let := W.sigmaCompact
  let := W.charts
  let := W.smoothAmbient
  let := W.atlasUpper.chartedSpace
  let := W.atlasUpper.isManifold
  have hDim : Fintype.card (Fin (d + 1)) = d + 1 := Fintype.card_fin _
  let : Fact (Module.finrank ℝ (Euc (d + 1)) = d + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hSphere : W.atlasLower.HasPositiveScalarCurvature := W.atlasLower.psc_of_roundSphere hd W.roundLower
  obtain ⟨G, hG⟩ := psc_of_compact_morseHessianBand W.height W.smoothHeight hDim W.compactBand
    W.distinctCriticalValues W.admissibleHessian W.lower_inside W.upper_inside W.increasing
    W.regularLower W.regularUpper W.atlasLower W.atlasUpper hSphere
  exact ⟨diffeomorphPullbackRiemannianMetric W.identifyUpper G,
    fun x => diffeomorphPullbackRiemannianMetric_positive W.identifyUpper G x (hG (W.identifyUpper x))⟩

end

end Uniruledness.AbelianCover
