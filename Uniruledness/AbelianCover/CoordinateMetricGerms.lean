import Mathlib.Analysis.Calculus.FDeriv.Congr
import Uniruledness.AbelianCover.ProductCoordinateDerivatives

/-!
# Locality of the coordinate scalar curvature formula
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem coordinatePartial_congr {f g : (I → ℝ) → ℝ} {x : I → ℝ}
    (h : f =ᶠ[𝓝 x] g) (i : I) : coordinatePartial f x i = coordinatePartial g x i := by
  unfold coordinatePartial
  rw [h.fderiv_eq (𝕜 := ℝ)]

/-- The Christoffel symbols at a point depend only on the metric near
that point. -/
theorem coordinateChristoffel_congr {g h : (I → ℝ) → Matrix I I ℝ} {x : I → ℝ}
    (he : g =ᶠ[𝓝 x] h) : coordinateChristoffel g x = coordinateChristoffel h x := by
  have hDeriv : metricCoordinateDerivative g x = metricCoordinateDerivative h x := by
    funext k i j
    exact coordinatePartial_congr (he.mono (fun y hy => congrArg (fun A : Matrix I I ℝ => A i j) hy)) k
  funext k i j
  unfold coordinateChristoffel
  rw [he.self_of_nhds, hDeriv]

/-- Scalar curvature computed with the metric's Christoffel symbols
depends only on the metric near the point. -/
theorem coordinateScalarCurvature_metric_congr {g h : (I → ℝ) → Matrix I I ℝ} {x : I → ℝ}
    (he : g =ᶠ[𝓝 x] h) :
    coordinateScalarCurvature g (coordinateChristoffel g) x =
      coordinateScalarCurvature h (coordinateChristoffel h) x := by
  have hChr : coordinateChristoffel g =ᶠ[𝓝 x] coordinateChristoffel h :=
    (eventually_eventually_nhds.mpr he).mono (fun _ heY => coordinateChristoffel_congr heY)
  have hDeriv : connectionCoordinateDerivative (coordinateChristoffel g) x =
      connectionCoordinateDerivative (coordinateChristoffel h) x := by
    funext l k i j
    exact coordinatePartial_congr (hChr.mono (fun y hy => congrFun (congrFun (congrFun hy k) i) j)) l
  simp only [coordinateScalarCurvature, he.self_of_nhds, hChr.self_of_nhds, hDeriv]

/-- The coordinate scalar curvature of a constant metric vanishes. -/
theorem coordinateScalarCurvature_const (A : Matrix I I ℝ) (x : I → ℝ) :
    coordinateScalarCurvature (fun _ => A) (coordinateChristoffel (fun _ => A)) x = 0 := by
  rw [coordinateChristoffel_const A]
  have hRicci : ricciFromConnection (fun _ _ _ : I => 0)
      (connectionCoordinateDerivative (fun _ _ _ _ => 0) x) = 0 := by
    ext i j
    simp [ricciFromConnection, connectionCoordinateDerivative, coordinatePartial]
  simp [coordinateScalarCurvature, hRicci]

end

end Uniruledness.AbelianCover
