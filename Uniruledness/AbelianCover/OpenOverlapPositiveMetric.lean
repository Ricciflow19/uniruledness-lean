import Uniruledness.AbelianCover.OpenOverlapManifold
import Uniruledness.AbelianCover.PositiveRiemannianCoordinateGluing

/-! Positive scalar curvature on a smooth overlap gluing. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Set
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace (I → ℝ) M]
  [ChartedSpace (I → ℝ) N] [IsManifold (𝓘(ℝ, I → ℝ)) ∞ M] [IsManifold (𝓘(ℝ, I → ℝ)) ∞ N]

private abbrev V := I → ℝ
private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)

/-- The smooth overlap gluing of two pieces admits a native PSC metric
when the transported charts have positive metric matrices agreeing on
the overlap under coordinate pullback. -/
theorem exists_openOverlapGlue_positiveRiemannianMetric
    (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn (Model I) (Model I) ∞ e e.source)
    (he' : ContMDiffOn (Model I) (Model I) ∞ e.symm e.target)
    (g : OpenPartialHomeomorph (OpenOverlapGlue e) (V (I := I)) → V (I := I) → Matrix I I ℝ) :
    letI := openOverlapChartedSpace (E := V (I := I)) e
    letI := openOverlapGlue_isManifold e he he'
    (∀ c ∈ atlas (V (I := I)) (OpenOverlapGlue e), ∀ x ∈ c.target, positiveSmoothCoordinateMetricAt (g c) x) →
    (∀ c d : OpenPartialHomeomorph (OpenOverlapGlue e) (V (I := I)),
      c ∈ atlas (V (I := I)) (OpenOverlapGlue e) → d ∈ atlas (V (I := I)) (OpenOverlapGlue e) →
      ∀ x ∈ (c.symm.trans d).source, g c x = coordinateMetricPullback (g d) (c.symm.trans d) x) →
    ∃ G : ContMDiffRiemannianMetric (Model I) ∞ (V (I := I)) (TangentSpace (M := OpenOverlapGlue e) (Model I)),
      ∀ q : OpenOverlapGlue e,
        let c := chartAt (V (I := I)) q
        let x := c q
        let H := riemannianMetricCoordinateMatrix G q (ContinuousLinearEquiv.refl ℝ (V (I := I)))
        H =ᶠ[𝓝 x] g c ∧ positiveSmoothCoordinateMetricAt H x := by
  letI := openOverlapChartedSpace (E := V (I := I)) e
  letI := openOverlapGlue_isManifold e he he'
  intro hPos hAgree
  let U (p : OpenOverlapGlue e) := (chartAt (V (I := I)) p).source
  let G (p : OpenOverlapGlue e) := g (chartAt (V (I := I)) p)
  have hU (p : OpenOverlapGlue e) : IsOpen (U p) := (chartAt (V (I := I)) p).open_source
  have hCover (q : OpenOverlapGlue e) : ∃ p, q ∈ U p := ⟨q, mem_chart_source (V (I := I)) q⟩
  have hLocal (p q : OpenOverlapGlue e) (hq : q ∈ U p) :
      positiveSmoothCoordinateMetricAt (G p) (chartAt (V (I := I)) p q) :=
    hPos _ (chart_mem_atlas (V (I := I)) p) _ ((chartAt (V (I := I)) p).map_source hq)
  have hCross (p p' q : OpenOverlapGlue e) (hq : q ∈ U p) (hq' : q ∈ U p') :
      G p (chartAt (V (I := I)) p q) =
        coordinateMetricPullback (G p') (realCoordinateChartChange p p') (chartAt (V (I := I)) p q) := by
    let c := chartAt (V (I := I)) p
    let d := chartAt (V (I := I)) p'
    have hq'' : c q ∈ (c.symm.trans d).source := by
      refine ⟨c.map_source hq, ?_⟩
      change c.symm (c q) ∈ d.source
      rwa [c.left_inv hq]
    exact hAgree c d (chart_mem_atlas (V (I := I)) p) (chart_mem_atlas (V (I := I)) p') (c q) hq''
  obtain ⟨metric, hMetric⟩ := exists_riemannianMetric_of_positive_coordinate_atlas
    id U hU hCover (fun _ => Subset.rfl) G hLocal hCross
  exact ⟨metric, fun q => hMetric q q (mem_chart_source (V (I := I)) q)⟩

end

end Uniruledness.AbelianCover
