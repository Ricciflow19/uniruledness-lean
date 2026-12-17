import Uniruledness.AbelianCover.CoordinateGeodesicSliceNaturality
import Uniruledness.AbelianCover.CoordinateStereographicNormalTube
import Uniruledness.AbelianCover.NativeCoordinateMetricCompatibility

/-! A single geometric tube induces compatible slice and base metrics in every chart. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {I J K M : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev V (I : Type*) := I → ℝ
private abbrev NativeMetric (I M : Type*) [Fintype I] [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ, I → ℝ) ∞ (I → ℝ) (TangentSpace (M := M) 𝓘(ℝ, I → ℝ))

set_option maxHeartbeats 2000000 in
/-- If two parametrizations describe the same map after a change of
coordinates, the ambient pullbacks are related by the parameter change.
The two ambient preferred chart centers may be different. -/
theorem coordinateMetricPullback_same_native_map
    (G : NativeMetric I M) (p p' : M) (F : V J → M) (F' : V K → M) (u : V J → V K) (z : V J)
    (hp : F z ∈ (chartAt (V I) p).source) (hp' : F z ∈ (chartAt (V I) p').source)
    (hF : ContinuousAt F z) (hu : DifferentiableAt ℝ u z)
    (hD : DifferentiableAt ℝ (chartAt (V I) p ∘ F) z)
    (hD' : DifferentiableAt ℝ (chartAt (V I) p' ∘ F') (u z))
    (hEq : F =ᶠ[𝓝 z] F' ∘ u) :
    coordinateMetricPullback (riemannianPreferredChartMatrix G p) (chartAt (V I) p ∘ F) z =
      coordinateMetricPullback (coordinateMetricPullback (riemannianPreferredChartMatrix G p')
        (chartAt (V I) p' ∘ F')) u z := by
  let c := chartAt (V I) p
  let c' := chartAt (V I) p'
  let T := c' ∘ c.symm
  let A := c ∘ F
  let A' := c' ∘ F'
  let g := riemannianPreferredChartMatrix G p
  let g' := riemannianPreferredChartMatrix G p'
  have hPoint : g (A z) = coordinateMetricPullback g' T (A z) :=
    (riemannianMetricCoordinateMatrix_chartChange G p p' (F z) hp hp').symm
  have hT : DifferentiableAt ℝ T (A z) := by
    have hx : A z ∈ c.target := c.map_source hp
    have hInv : MDifferentiableAt 𝓘(ℝ, V I) 𝓘(ℝ, V I) c.symm (A z) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hx
    have hF' : MDifferentiableAt 𝓘(ℝ, V I) 𝓘(ℝ, V I) c' (c.symm (A z)) :=
      mdifferentiableAt_atlas (chart_mem_atlas _ _) ((c.left_inv hp).symm ▸ hp')
    exact (hF'.comp (A z) hInv).differentiableAt
  have hNear : ∀ᶠ w in 𝓝 z, F w ∈ c.source := hF.eventually (c.open_source.eventually_mem hp)
  have hGerm : T ∘ A =ᶠ[𝓝 z] A' ∘ u := by
    filter_upwards [hNear, hEq] with w hw he
    change c' (c.symm (c (F w))) = c' (F' (u w))
    rw [c.left_inv hw]
    exact congrArg c' he
  change coordinateMetricPullback g A z = coordinateMetricPullback (coordinateMetricPullback g' A') u z
  calc
    _ = coordinateMetricPullback (coordinateMetricPullback g' T) A z := by
      unfold coordinateMetricPullback
      change _ * g (A z) * _ = _ * coordinateMetricPullback g' T (A z) * _
      rw [hPoint]
    _ = coordinateMetricPullback g' (T ∘ A) z := (coordinateMetricPullback_comp g' T A z hT hD).symm
    _ = coordinateMetricPullback g' (A' ∘ u) z := by
      simp only [coordinateMetricPullback, coordinateJacobianMatrix, hGerm.fderiv_eq, hGerm.self_of_nhds]
    _ = _ := coordinateMetricPullback_comp g' A' u z hD' hu

/-- Geodesic slice coefficients agree on an overlap whenever the local
geodesic positions describe the same normal tube there. -/
theorem coordinateGeodesicSlicePullbackMetric_same_native_tube
    (G : NativeMetric I M) (p p' : M) (F : V J → M) (F' : V K → M) (u : V J → V K)
    (Ψ : ℝ × V J → V I × V I) (Ψ' : ℝ × V K → V I × V I) (r : ℝ) (z : V J)
    (hp : F z ∈ (chartAt (V I) p).source) (hp' : F z ∈ (chartAt (V I) p').source)
    (hF : ContinuousAt F z) (hu : DifferentiableAt ℝ u z)
    (hD : DifferentiableAt ℝ Ψ (r, z)) (hD' : DifferentiableAt ℝ Ψ' (r, u z))
    (hEq : F =ᶠ[𝓝 z] F' ∘ u)
    (hPsi : (fun x => (Ψ (r, x)).1) =ᶠ[𝓝 z] chartAt (V I) p ∘ F)
    (hPsi' : (fun x => (Ψ' (r, x)).1) =ᶠ[𝓝 (u z)] chartAt (V I) p' ∘ F') :
    coordinateGeodesicSlicePullbackMetric (riemannianPreferredChartMatrix G p) Ψ r z =
      coordinateMetricPullback (coordinateGeodesicSlicePullbackMetric (riemannianPreferredChartMatrix G p') Ψ' r) u z := by
  have hD₀ : DifferentiableAt ℝ (fun y => (Ψ (r, y)).1) z :=
    hD.fst.comp z ((differentiableAt_const r).prodMk differentiableAt_id)
  have hD₁ : DifferentiableAt ℝ (fun y => (Ψ' (r, y)).1) (u z) :=
    hD'.fst.comp (u z) ((differentiableAt_const r).prodMk differentiableAt_id)
  have hC₀ := hD₀.congr_of_eventuallyEq hPsi.symm
  have hC₁ := hD₁.congr_of_eventuallyEq hPsi'.symm
  have h := coordinateMetricPullback_same_native_map G p p' F F' u z hp hp' hF hu hC₀ hC₁ hEq
  rw [coordinateGeodesicSlicePullbackMetric_eq_coordinateMetricPullback _ _ _ _ hD]
  have hSaved : coordinateGeodesicSlicePullbackMetric (riemannianPreferredChartMatrix G p') Ψ' r (u z) =
      coordinateMetricPullback (riemannianPreferredChartMatrix G p') (chartAt (V I) p' ∘ F') (u z) := by
    rw [coordinateGeodesicSlicePullbackMetric_eq_coordinateMetricPullback _ _ _ _ hD']
    simp only [coordinateMetricPullback, coordinateJacobianMatrix, hPsi'.fderiv_eq, hPsi'.self_of_nhds]
  calc
    _ = coordinateMetricPullback (riemannianPreferredChartMatrix G p) (chartAt (V I) p ∘ F) z := by
      simp only [coordinateMetricPullback, coordinateJacobianMatrix, hPsi.fderiv_eq, hPsi.self_of_nhds]
    _ = _ := h
    _ = _ := by
      unfold coordinateMetricPullback
      change _ * coordinateMetricPullback (riemannianPreferredChartMatrix G p') (chartAt (V I) p' ∘ F') (u z) * _ =
        _ * coordinateGeodesicSlicePullbackMetric (riemannianPreferredChartMatrix G p') Ψ' r (u z) * _
      rw [hSaved]

/-- The base metric used in base straightening is the ordinary
pullback by the local zero-section map. -/
theorem coordinateGeodesicTubeBaseMetric_eq_pullback
    (g : V I → Matrix I I ℝ) (s : V J → V I) : coordinateGeodesicTubeBaseMetric g s = coordinateMetricPullback g s := by
  funext x
  ext i j
  exact (coordinateMetricPullback_apply g s x i j).symm

end

end Uniruledness.AbelianCover
