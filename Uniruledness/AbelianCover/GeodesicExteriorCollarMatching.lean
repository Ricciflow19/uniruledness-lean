import Uniruledness.AbelianCover.CoordinateGeodesicCollarPositiveScalar
import Uniruledness.AbelianCover.CoordinateGeodesicBentMetric
import Uniruledness.AbelianCover.OpenSubsetMetricPullback

/-! Identify the outer collar with the actual restricted ambient metric. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {I J M : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev Coord (I : Type*) := I → ℝ
private abbrev Collar (J : Type*) := PUnit.{1} ⊕ J
private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, Coord I)

/-- If the position component of the geodesic is the actual exterior
parametrization in an ambient chart, the outer metric germ gives the
pullback of the restricted native metric in every exterior chart. -/
theorem geodesicExteriorCollar_matches_restricted_metric
    (U : Opens M)
    (G : ContMDiffRiemannianMetric (Model I) ∞ (Coord I) (TangentSpace (M := M) (Model I)))
    (Ψ : ℝ × Coord J → Coord I × Coord I) (P : Coord (Collar J) → U)
    (H : Coord (Collar J) → Matrix (Collar J) (Collar J) ℝ)
    (q : Coord J) (s d : ℝ) (p : M) (a : U)
    (hΨ : DifferentiableAt ℝ Ψ (s + d, q))
    (hP : MDifferentiableAt (Model (Collar J)) (Model I) P (collarCoordinatePoint s q))
    (hA : P (collarCoordinatePoint s q) ∈ (chartAt (Coord I) a).source)
    (hB : (P (collarCoordinatePoint s q)).1 ∈ (chartAt (Coord I) p).source)
    (hPhi : (chartAt (Coord I) p ∘ Subtype.val ∘ P) =ᶠ[𝓝 (collarCoordinatePoint s q)]
      (fun z => (Ψ (collarCoordinateComponents (coordinateCollarRadialShift d z))).1))
    (hH : H =ᶠ[𝓝 (collarCoordinatePoint s q)] coordinateMetricPullback
      (coordinateGeodesicCollarPullbackMetric (riemannianPreferredChartMatrix G p) Ψ) (coordinateCollarRadialShift d)) :
    H (collarCoordinatePoint s q) = coordinateMetricPullback
      (riemannianPreferredChartMatrix (openSubsetRiemannianMetric U G) a)
      (chartAt (Coord I) a ∘ P) (collarCoordinatePoint s q) := by
  let z := collarCoordinatePoint s q
  let A := coordinateCollarRadialShift (J := J) d
  let B (w : Coord (Collar J)) := (Ψ (collarCoordinateComponents w)).1
  let D := chartAt (Coord I) p ∘ Subtype.val ∘ P
  have hA' : DifferentiableAt ℝ A z := by
    exact (differentiableAt_id.add_const (collarCoordinatePoint d 0)).congr_of_eventuallyEq
      (.of_forall (coordinateCollarRadialShift_eq_add d))
  have hB' : DifferentiableAt ℝ B (A z) := by
    have h : collarCoordinateComponents (A z) = (s + d, q) := rfl
    exact (h.symm ▸ hΨ).fst.comp (A z) (collarCoordinateComponents (I := J)).differentiableAt
  have hD : D =ᶠ[𝓝 z] B ∘ A := hPhi
  calc
    H z = coordinateMetricPullback
        (coordinateGeodesicCollarPullbackMetric (riemannianPreferredChartMatrix G p) Ψ) A z := hH.self_of_nhds
    _ = coordinateMetricPullback (coordinateMetricPullback (riemannianPreferredChartMatrix G p) B) A z := by
      rw [coordinateGeodesicCollarPullbackMetric_eq_coordinateMetricPullback]
    _ = coordinateMetricPullback (riemannianPreferredChartMatrix G p) (B ∘ A) z :=
      (coordinateMetricPullback_comp _ B A z hB' hA').symm
    _ = coordinateMetricPullback (riemannianPreferredChartMatrix G p) D z := by
      simp only [coordinateMetricPullback, coordinateJacobianMatrix, hD.fderiv_eq, hD.self_of_nhds]
    _ = _ := (openSubsetRiemannianMetric_coordinatePullback U G P z a p hP hA hB).symm

end

end Uniruledness.AbelianCover
