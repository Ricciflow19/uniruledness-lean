import Uniruledness.AbelianCover.CollaredOpenOverlapGluing
import Uniruledness.AbelianCover.MatchedRiemannianMetricGluing

/-! Compact Hausdorff surgery gluings with compatible native PSC metrics. -/

namespace Uniruledness.AbelianCover

open Bundle Matrix Set
open scoped ContDiff Manifold

noncomputable section

universe u

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  [ChartedSpace (I → ℝ) M] [ChartedSpace (I → ℝ) N]
  [IsManifold (𝓘(ℝ, I → ℝ)) ∞ M] [IsManifold (𝓘(ℝ, I → ℝ)) ∞ N]

private abbrev V := I → ℝ
private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev Metric (I : Type*) [Fintype I] (P : Type*) [TopologicalSpace P] [ChartedSpace (I → ℝ) P]
    [IsManifold (Model I) ∞ P] := ContMDiffRiemannianMetric (Model I) ∞ (V (I := I)) (TangentSpace (M := P) (Model I))

/-- An admissible collared attachment with matching native PSC metrics
is a compact Hausdorff smooth manifold with a native PSC metric. -/
theorem exists_compact_positiveRiemannianMetric_of_collared_attachment
    (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn (Model I) (Model I) ∞ e e.source)
    (he' : ContMDiffOn (Model I) (Model I) ∞ e.symm e.target)
    (r : M → ℝ) (s : N → ℝ) (hr : Continuous r) (hs : Continuous s)
    (a c b : ℝ) (hac : a < c) (hcb : c < b)
    (hRange : ∀ y, s y < b)
    (hSource : e.source = r ⁻¹' Iio b) (hTarget : e.target = s ⁻¹' Ioi a)
    (hRadial : ∀ x ∈ e.source, r x = s (e x))
    (hK : IsCompact {x | c ≤ r x}) (hL : IsCompact {y | s y ≤ c})
    (G₀ : Metric I M) (G₁ : Metric I N)
    (hG₀ : ∀ p : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G₀ p) (chartAt (V (I := I)) p p))
    (hG₁ : ∀ p : N, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G₁ p) (chartAt (V (I := I)) p p))
    (hLeft : ∀ p : M, ∀ p' : N,
      let u := (chartAt (V (I := I)) p).lift_openEmbedding (openOverlapGlueInl_isOpenEmbedding e)
      let w := (chartAt (V (I := I)) p').lift_openEmbedding (openOverlapGlueInr_isOpenEmbedding e)
      ∀ x ∈ (u.symm.trans w).source,
        riemannianPreferredChartMatrix G₀ p x =
          coordinateMetricPullback (riemannianPreferredChartMatrix G₁ p') (u.symm.trans w) x)
    (hRight : ∀ p : N, ∀ p' : M,
      let u := (chartAt (V (I := I)) p).lift_openEmbedding (openOverlapGlueInr_isOpenEmbedding e)
      let w := (chartAt (V (I := I)) p').lift_openEmbedding (openOverlapGlueInl_isOpenEmbedding e)
      ∀ x ∈ (u.symm.trans w).source,
        riemannianPreferredChartMatrix G₁ p x =
          coordinateMetricPullback (riemannianPreferredChartMatrix G₀ p') (u.symm.trans w) x) :
    letI := openOverlapChartedSpace (E := V (I := I)) e
    letI := openOverlapGlue_isManifold e he he'
    CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
      ∃ G : Metric I (OpenOverlapGlue e), ∀ q : OpenOverlapGlue e,
        positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G q) (chartAt (V (I := I)) q q) := by
  obtain ⟨hCompact, hHausdorff⟩ := collaredOpenOverlapGlue_compactHausdorff e r s hr hs a c b hac hcb
    hRange hSource hTarget hRadial hK hL
  exact ⟨hCompact, hHausdorff, exists_matchedOpenOverlap_positiveRiemannianMetric e he he' G₀ G₁ hG₀ hG₁ hLeft hRight⟩

end

end Uniruledness.AbelianCover
