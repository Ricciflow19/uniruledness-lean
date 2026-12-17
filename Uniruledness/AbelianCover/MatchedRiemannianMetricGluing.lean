import Uniruledness.AbelianCover.OpenOverlapManifold
import Uniruledness.AbelianCover.NativeCoordinateMetricCompatibility

/-! Gluing native PSC metrics with matching overlap matrices. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Set Topology
open scoped ContDiff Manifold

noncomputable section

universe u

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (I → ℝ) M] [ChartedSpace (I → ℝ) N]
  [IsManifold (𝓘(ℝ, I → ℝ)) ∞ M] [IsManifold (𝓘(ℝ, I → ℝ)) ∞ N]

private abbrev V := I → ℝ
private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev Metric (I : Type*) [Fintype I] (P : Type*) [TopologicalSpace P] [ChartedSpace (I → ℝ) P]
    [IsManifold (Model I) ∞ P] := ContMDiffRiemannianMetric (Model I) ∞ (V (I := I)) (TangentSpace (M := P) (Model I))

private theorem liftedMetric_positiveAt {P : Type*} [TopologicalSpace P] (G : Metric I M)
    {f : M → P} (hf : IsOpenEmbedding f) (p : M) (q : P)
    (hq : q ∈ ((chartAt (V (I := I)) p).lift_openEmbedding hf).source)
    (hG : ∀ x : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (V (I := I)) x x)) :
    positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G p)
      ((chartAt (V (I := I)) p).lift_openEmbedding hf q) := by
  rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact riemannianMetricCoordinateMatrix_positive_chart_independent G x p x (mem_chart_source _ _) hx (hG x)

private theorem liftedMetric_samePiece_pullback {P : Type*} [TopologicalSpace P] (G : Metric I M)
    {f : M → P} (hf : IsOpenEmbedding f) (p p' : M) (q : P)
    (hq : q ∈ ((chartAt (V (I := I)) p).lift_openEmbedding hf).source)
    (hq' : q ∈ ((chartAt (V (I := I)) p').lift_openEmbedding hf).source) :
    let c := (chartAt (V (I := I)) p).lift_openEmbedding hf
    let d := (chartAt (V (I := I)) p').lift_openEmbedding hf
    riemannianPreferredChartMatrix G p (c q) =
      coordinateMetricPullback (riemannianPreferredChartMatrix G p') (c.symm.trans d) (c q) := by
  rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hq hq'
  obtain ⟨x, hx, rfl⟩ := hq
  obtain ⟨y, hy, hEq⟩ := hq'
  have hxy := hf.injective hEq
  subst y
  dsimp only
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply, OpenPartialHomeomorph.lift_openEmbedding_trans]
  exact (riemannianMetricCoordinateMatrix_chartChange G p p' x hx hy).symm

set_option maxHeartbeats 2600000 in
/-- Two native PSC metrics glue along a smooth open overlap if their
matrices match under the overlap coordinate changes. Compatibility
within each piece follows from its original metric tensor. -/
theorem exists_matchedOpenOverlap_positiveRiemannianMetric
    (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn (Model I) (Model I) ∞ e e.source)
    (he' : ContMDiffOn (Model I) (Model I) ∞ e.symm e.target)
    (G₀ : Metric I M) (G₁ : Metric I N)
    (hG₀ : ∀ p : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G₀ p) (chartAt (V (I := I)) p p))
    (hG₁ : ∀ p : N, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G₁ p) (chartAt (V (I := I)) p p))
    (hLeft : ∀ p : M, ∀ p' : N,
      let c := (chartAt (V (I := I)) p).lift_openEmbedding (openOverlapGlueInl_isOpenEmbedding e)
      let d := (chartAt (V (I := I)) p').lift_openEmbedding (openOverlapGlueInr_isOpenEmbedding e)
      ∀ x ∈ (c.symm.trans d).source,
        riemannianPreferredChartMatrix G₀ p x =
          coordinateMetricPullback (riemannianPreferredChartMatrix G₁ p') (c.symm.trans d) x)
    (hRight : ∀ p : N, ∀ p' : M,
      let c := (chartAt (V (I := I)) p).lift_openEmbedding (openOverlapGlueInr_isOpenEmbedding e)
      let d := (chartAt (V (I := I)) p').lift_openEmbedding (openOverlapGlueInl_isOpenEmbedding e)
      ∀ x ∈ (c.symm.trans d).source,
        riemannianPreferredChartMatrix G₁ p x =
          coordinateMetricPullback (riemannianPreferredChartMatrix G₀ p') (c.symm.trans d) x) :
    letI := openOverlapChartedSpace (E := V (I := I)) e
    letI := openOverlapGlue_isManifold e he he'
    ∃ G : Metric I (OpenOverlapGlue e), ∀ q : OpenOverlapGlue e,
      positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G q) (chartAt (V (I := I)) q q) := by
  letI := openOverlapChartedSpace (E := V (I := I)) e
  letI := openOverlapGlue_isManifold e he he'
  let c (q : OpenOverlapGlue e) := chartAt (V (I := I)) q
  let lift₀ (p : M) := (chartAt (V (I := I)) p).lift_openEmbedding (openOverlapGlueInl_isOpenEmbedding e)
  let lift₁ (p : N) := (chartAt (V (I := I)) p).lift_openEmbedding (openOverlapGlueInr_isOpenEmbedding e)
  have hChoice (q : OpenOverlapGlue e) : ∃ a : V (I := I) → Matrix I I ℝ,
      (∃ p : M, c q = lift₀ p ∧ a = riemannianPreferredChartMatrix G₀ p) ∨
      ∃ p : N, c q = lift₁ p ∧ a = riemannianPreferredChartMatrix G₁ p := by
    rcases openOverlapChartAt_from_piece (E := V (I := I)) e q with ⟨p, _, hp⟩ | ⟨p, _, hp⟩
    · exact ⟨riemannianPreferredChartMatrix G₀ p, Or.inl ⟨p, hp, rfl⟩⟩
    · exact ⟨riemannianPreferredChartMatrix G₁ p, Or.inr ⟨p, hp, rfl⟩⟩
  choose a ha using hChoice
  let U (p : OpenOverlapGlue e) := (c p).source
  have hPos (p q : OpenOverlapGlue e) (hq : q ∈ U p) : positiveSmoothCoordinateMetricAt (a p) (c p q) := by
    change q ∈ (c p).source at hq
    rcases ha p with ⟨p₀, hc, ha₀⟩ | ⟨p₁, hc, ha₁⟩
    · rw [hc] at hq
      rw [hc, ha₀]
      exact liftedMetric_positiveAt G₀ (openOverlapGlueInl_isOpenEmbedding e) p₀ q hq hG₀
    · rw [hc] at hq
      rw [hc, ha₁]
      exact liftedMetric_positiveAt G₁ (openOverlapGlueInr_isOpenEmbedding e) p₁ q hq hG₁
  have hEq (p p' q : OpenOverlapGlue e) (hq : q ∈ U p) (hq' : q ∈ U p') :
      a p (c p q) = coordinateMetricPullback (a p') ((c p).symm.trans (c p')) (c p q) := by
    change q ∈ (c p).source at hq
    change q ∈ (c p').source at hq'
    have ht : c p q ∈ ((c p).symm.trans (c p')).source := by
      refine ⟨(c p).map_source hq, ?_⟩
      change (c p).symm (c p q) ∈ (c p').source
      rwa [(c p).left_inv hq]
    rcases ha p with ⟨p₀, hc, ha₀⟩ | ⟨p₁, hc, ha₁⟩ <;>
      rcases ha p' with ⟨p₀', hd, hb₀⟩ | ⟨p₁', hd, hb₁⟩
    · rw [hc] at hq
      rw [hd] at hq'
      rw [hc, hd, ha₀, hb₀]
      exact liftedMetric_samePiece_pullback G₀ (openOverlapGlueInl_isOpenEmbedding e) p₀ p₀' q hq hq'
    · rw [hc, hd] at ht
      rw [hc, hd, ha₀, hb₁]
      exact hLeft p₀ p₁' _ ht
    · rw [hc, hd] at ht
      rw [hc, hd, ha₁, hb₀]
      exact hRight p₁ p₀' _ ht
    · rw [hc] at hq
      rw [hd] at hq'
      rw [hc, hd, ha₁, hb₁]
      exact liftedMetric_samePiece_pullback G₁ (openOverlapGlueInr_isOpenEmbedding e) p₁ p₁' q hq hq'
  obtain ⟨G, hG⟩ := exists_riemannianMetric_of_positive_coordinate_atlas id U
    (fun p => (c p).open_source) (fun q => ⟨q, mem_chart_source (V (I := I)) q⟩)
    (fun _ => Subset.rfl) a hPos hEq
  exact ⟨G, fun q => (hG q q (mem_chart_source (V (I := I)) q)).2⟩

end

end Uniruledness.AbelianCover
