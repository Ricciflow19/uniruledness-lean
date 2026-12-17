import Uniruledness.AbelianCover.CoordinateMetricGerms
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Gluing smooth positive-scalar-curvature coordinate metrics
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev Coordinates := I → ℝ
private abbrev MetricMatrix := Matrix I I ℝ

/-- A smooth positive definite coordinate metric with positive scalar
curvature at the indicated point. -/
def positiveSmoothCoordinateMetricAt (g : Coordinates (I := I) → MetricMatrix (I := I))
    (x : Coordinates (I := I)) : Prop :=
  (g x).PosDef ∧ (∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x) ∧
    0 < coordinateScalarCurvature g (coordinateChristoffel g) x

/-- All three conditions are determined by the germ of the metric. -/
theorem positiveSmoothCoordinateMetricAt_congr {g h : Coordinates (I := I) → MetricMatrix (I := I)}
    {x : Coordinates (I := I)} (hEq : g =ᶠ[𝓝 x] h) :
    positiveSmoothCoordinateMetricAt g x ↔ positiveSmoothCoordinateMetricAt h x := by
  have hOne {g h : Coordinates (I := I) → MetricMatrix (I := I)} (he : g =ᶠ[𝓝 x] h) :
      positiveSmoothCoordinateMetricAt h x → positiveSmoothCoordinateMetricAt g x := by
    rintro ⟨hPos, hSmooth, hScalar⟩
    refine ⟨he.self_of_nhds.symm ▸ hPos, fun i j => ?_, ?_⟩
    · exact (hSmooth i j).congr_of_eventuallyEq (he.mono fun _ hy => congrArg (fun A : MetricMatrix (I := I) => A i j) hy)
    · rw [coordinateScalarCurvature_metric_congr he]
      exact hScalar
  exact ⟨hOne hEq.symm, hOne hEq⟩

/-- Use the first metric on its chart region and the second metric
elsewhere. On an overlap the two local definitions agree. -/
def coordinateMetricGlue (U : Set (Coordinates (I := I)))
    (g h : Coordinates (I := I) → MetricMatrix (I := I)) (x : Coordinates (I := I)) : MetricMatrix (I := I) :=
  open Classical in if x ∈ U then g x else h x

/-- On the union of the two charts, the glued metric is locally
one of its defining metrics and has positive scalar curvature. -/
theorem coordinateMetricGlue_positive {U V : Set (Coordinates (I := I))}
    (hU : IsOpen U) (hV : IsOpen V) {g h : Coordinates (I := I) → MetricMatrix (I := I)}
    (hAgree : EqOn g h (U ∩ V))
    (hg : ∀ x ∈ U, positiveSmoothCoordinateMetricAt g x)
    (hh : ∀ x ∈ V, positiveSmoothCoordinateMetricAt h x)
    {x : Coordinates (I := I)} (hx : x ∈ U ∪ V) :
    positiveSmoothCoordinateMetricAt (coordinateMetricGlue U g h) x := by
  classical
  rcases hx with hx | hx
  · have hG : coordinateMetricGlue U g h =ᶠ[𝓝 x] g :=
      (hU.eventually_mem hx).mono (fun y hy => by simp [coordinateMetricGlue, hy])
    exact (positiveSmoothCoordinateMetricAt_congr hG).mpr (hg x hx)
  · have hH : coordinateMetricGlue U g h =ᶠ[𝓝 x] h := by
      filter_upwards [hV.eventually_mem hx] with y hy
      by_cases hY : y ∈ U
      · simpa [coordinateMetricGlue, hY] using hAgree ⟨hY, hy⟩
      · simp [coordinateMetricGlue, hY]
    exact (positiveSmoothCoordinateMetricAt_congr hH).mpr (hh x hx)

end

end Uniruledness.AbelianCover
