import Uniruledness.AbelianCover.OpenSubsetRiemannianMetric
import Uniruledness.AbelianCover.RealModelTangentMaps
import Uniruledness.AbelianCover.RiemannianTangentIsometryCoordinates
import Uniruledness.AbelianCover.CoordinatePullbackComposition

/-! Pullback of a restricted metric through arbitrary smooth coordinates. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {I J M : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)

set_option maxHeartbeats 1400000 in
/-- Pulling back the native metric on an open submanifold gives exactly
the ambient pullback, even when the ambient preferred chart is centered
outside the open submanifold. -/
theorem openSubsetRiemannianMetric_coordinatePullback
    (U : Opens M)
    (G : ContMDiffRiemannianMetric (Model I) ∞ (I → ℝ) (TangentSpace (M := M) (Model I)))
    (F : (J → ℝ) → U) (z : J → ℝ) (a : U) (p : M)
    (hF : MDifferentiableAt (Model J) (Model I) F z)
    (ha : F z ∈ (chartAt (I → ℝ) a).source)
    (hp : (F z).1 ∈ (chartAt (I → ℝ) p).source) :
    coordinateMetricPullback (riemannianPreferredChartMatrix (openSubsetRiemannianMetric U G) a)
      (chartAt (I → ℝ) a ∘ F) z =
    coordinateMetricPullback (riemannianPreferredChartMatrix G p)
      (chartAt (I → ℝ) p ∘ Subtype.val ∘ F) z := by
  let c := chartAt (I → ℝ) a
  let d := chartAt (I → ℝ) p
  let e : U → M := Subtype.val
  let x := c (F z)
  let Q := c ∘ F
  let S := d ∘ e ∘ c.symm
  have hx : x ∈ c.target := c.map_source ha
  have hBase : c.symm x = F z := c.left_inv ha
  have he (y : U) : MDifferentiableAt (Model I) (Model I) e y :=
    (contMDiff_subtype_val (U := U) (I := Model I) (n := ∞) y).mdifferentiableAt (by simp)
  have hIso (u w : I → ℝ) : G.inner (e (c.symm x))
      ((mfderiv (Model I) (Model I) e (c.symm x)) u) ((mfderiv (Model I) (Model I) e (c.symm x)) w) =
        (openSubsetRiemannianMetric U G).inner (c.symm x) u w := by
    rw [show (mfderiv (Model I) (Model I) e (c.symm x) : (I → ℝ) →L[ℝ] (I → ℝ)) =
      ContinuousLinearMap.id ℝ (I → ℝ) from mfderiv_openSubset_val U (c.symm x)]
    rfl
  have hMat : riemannianPreferredChartMatrix (openSubsetRiemannianMetric U G) a x =
      coordinateMetricPullback (riemannianPreferredChartMatrix G p) S x :=
    riemannianPreferredChartMatrix_pullback_of_tangent_isometry (openSubsetRiemannianMetric U G) G e a p x
      hx (hBase.symm ▸ hp) (he _) hIso
  have hDC : MDifferentiableAt (Model I) (Model I) c (F z) := mdifferentiableAt_atlas (chart_mem_atlas _ _) ha
  have hDC' : MDifferentiableAt (Model I) (Model I) c.symm x := mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hx
  have hDD : MDifferentiableAt (Model I) (Model I) d (e (c.symm x)) :=
    mdifferentiableAt_atlas (chart_mem_atlas _ _) (hBase.symm ▸ hp)
  have hDQ : DifferentiableAt ℝ Q z := (hDC.comp z hF).differentiableAt
  have hDS : DifferentiableAt ℝ S x := (hDD.comp x ((he _).comp x hDC')).differentiableAt
  have hNear : ∀ᶠ w in 𝓝 z, F w ∈ c.source := hF.continuousAt.eventually (c.open_source.eventually_mem ha)
  have hGerm : S ∘ Q =ᶠ[𝓝 z] d ∘ e ∘ F := hNear.mono fun w hw => by
    change d (e (c.symm (c (F w)))) = d (e (F w))
    rw [c.left_inv hw]
  change coordinateMetricPullback (riemannianPreferredChartMatrix (openSubsetRiemannianMetric U G) a) Q z =
    coordinateMetricPullback (riemannianPreferredChartMatrix G p) (d ∘ e ∘ F) z
  calc
    _ = coordinateMetricPullback (coordinateMetricPullback (riemannianPreferredChartMatrix G p) S) Q z := by
      unfold coordinateMetricPullback
      change _ * riemannianPreferredChartMatrix (openSubsetRiemannianMetric U G) a x * _ =
        _ * coordinateMetricPullback (riemannianPreferredChartMatrix G p) S x * _
      rw [hMat]
    _ = coordinateMetricPullback (riemannianPreferredChartMatrix G p) (S ∘ Q) z :=
      (coordinateMetricPullback_comp _ S Q z hDS hDQ).symm
    _ = _ := by
      simp only [coordinateMetricPullback, coordinateJacobianMatrix, hGerm.fderiv_eq, hGerm.self_of_nhds]

end

end Uniruledness.AbelianCover
