import Uniruledness.AbelianCover.DiffeomorphismPSC
import Uniruledness.AbelianCover.RegularBandFlow
import Uniruledness.AbelianCover.RegularLevelManifold

/-! Positive scalar curvature passes between levels of a compact regular band. -/

namespace Uniruledness.AbelianCover

open Bundle Set
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type*} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev Slice (d : ℕ) := Fin d → ℝ
private abbrev Metric (d : ℕ) (P : Type*) [TopologicalSpace P] [ChartedSpace (Slice d) P]
    [IsManifold (Model (Fin d)) ∞ P] :=
  ContMDiffRiemannianMetric (Model (Fin d)) ∞ (Slice d) (TangentSpace (M := P) (Model (Fin d)))

/-- The regular band flow gives a diffeomorphism between the two
native regular levels in their sliced smooth structures. -/
theorem exists_compactRegularBand_levelDiffeomorph (f : M → ℝ)
    (hf : ContMDiff (Model I) 𝓘(ℝ, ℝ) ∞ f)
    {l u a b : ℝ} (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → mfderiv (Model I) 𝓘(ℝ, ℝ) f x ≠ 0)
    {d : ℕ} (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    Nonempty ({x // f x = a} ≃ₘ^∞⟮Model (Fin d), Model (Fin d)⟯ {x // f x = b}) := by
  obtain ⟨D, hD⟩ := exists_compactRegularBand_ambientDiffeomorph f hf ha hb hK hRegular
  exact ⟨A.restrictDiffeomorph B D hD⟩

/-- In a compact band without critical points a native metric of
positive scalar curvature on one level gives such a metric on any
other level in the interior of the band. -/
theorem exists_compactRegularBand_positiveRiemannianMetric (f : M → ℝ)
    (hf : ContMDiff (Model I) 𝓘(ℝ, ℝ) ∞ f)
    {l u a b : ℝ} (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → mfderiv (Model I) 𝓘(ℝ, ℝ) f x ≠ 0)
    {d : ℕ} (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d) :
    letI := A.chartedSpace
    letI := A.isManifold
    letI := B.chartedSpace
    letI := B.isManifold
    (∃ G : Metric d {x // f x = a}, ∀ p : {x // f x = a},
      positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G p) (chartAt (Slice d) p p)) →
    ∃ G : Metric d {x // f x = b}, ∀ p : {x // f x = b},
      positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G p) (chartAt (Slice d) p p) := by
  let := A.chartedSpace
  let := A.isManifold
  let := B.chartedSpace
  let := B.isManifold
  rintro ⟨G, hG⟩
  obtain ⟨D⟩ := exists_compactRegularBand_levelDiffeomorph f hf ha hb hK hRegular A B
  exact ⟨diffeomorphPullbackRiemannianMetric (I := Fin d) D.symm G,
    fun p => diffeomorphPullbackRiemannianMetric_positive (I := Fin d) D.symm G p (hG (D.symm p))⟩

end

end Uniruledness.AbelianCover
