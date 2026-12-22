import Uniruledness.AbelianCover.CoordinatePullbackComposition
import Uniruledness.AbelianCover.CoordinateCollarReflection

/-! Coordinate metric relations under a fixed change of linear model. -/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Field (I : Type*) := V I → Matrix I I ℝ

/-- Pulling a metric through a linear model change and back recovers
its original coefficients at every coordinate point. -/
theorem coordinateMetricPullback_linear_cancel (g : Field I) (L : V I ≃L[ℝ] V J) (z : V I) :
    coordinateMetricPullback (coordinateMetricPullback g L.symm) L z = g z := by
  rw [← coordinateMetricPullback_comp g L.symm L z L.symm.differentiableAt L.differentiableAt]
  have h : (L.symm ∘ L : V I → V I) = id := funext L.symm_apply_apply
  rw [h, coordinateMetricPullback_id]

/-- Pullback along a conjugated coordinate transition commutes with
transporting the coefficient matrix to the new model. -/
theorem coordinateMetricPullback_linear_conjugation (g : Field I) (L : V I ≃L[ℝ] V J)
    (f : V I → V I) (z : V I) (hf : DifferentiableAt ℝ f z) :
    coordinateMetricPullback (coordinateMetricPullback g L.symm) (L ∘ f ∘ L.symm) (L z) =
      coordinateMetricPullback (coordinateMetricPullback g f) L.symm (L z) := by
  have hAt : DifferentiableAt ℝ f (L.symm (L z)) := by simpa only [L.symm_apply_apply]
  have hCompose : DifferentiableAt ℝ (L ∘ f ∘ L.symm) (L z) :=
    L.differentiableAt.comp (L z) (hAt.comp (L z) L.symm.differentiableAt)
  have hEq : (L.symm ∘ L ∘ f ∘ L.symm : V J → V I) = f ∘ L.symm := funext fun _ => L.symm_apply_apply _
  rw [← coordinateMetricPullback_comp g L.symm _ (L z) L.symm.differentiableAt hCompose,
    hEq, coordinateMetricPullback_comp g f L.symm (L z) hAt L.symm.differentiableAt]

/-- A linear coordinate change preserves the smooth PSC condition. -/
theorem positiveSmoothCoordinateMetricAt_linear_change (g : Field I) (L : V I ≃L[ℝ] V J) (z : V I)
    (hg : positiveSmoothCoordinateMetricAt g z)
    (hSymm : ∀ᶠ y in 𝓝 z, ∀ i j, g y i j = g y j i) :
    positiveSmoothCoordinateMetricAt (coordinateMetricPullback g L.symm) (L z) := by
  have hPt : L.symm (L z) = z := L.symm_apply_apply z
  exact positiveSmoothCoordinateMetricAt_pullback g L.symm (L z) L.symm L.symm.hasFDerivAt
    L.symm.contDiff.contDiffAt (hPt.symm ▸ hg) (hPt.symm ▸ hSymm)

end

end Uniruledness.AbelianCover
