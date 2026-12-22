import Uniruledness.AbelianCover.RiemannianTangentIsometryCoordinates
import Uniruledness.AbelianCover.DiffeomorphismRiemannianMetric

/-! Transport of native positive scalar curvature by a smooth diffeomorphism. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Set
open scoped ContDiff Manifold Topology

noncomputable section

universe u v

variable {I J : Type u} {M N : Type v} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [TopologicalSpace N] [ChartedSpace (J → ℝ) N] [IsManifold 𝓘(ℝ, J → ℝ) ∞ N]

private abbrev V (I : Type u) := I → ℝ
private abbrev Model (I : Type u) [Fintype I] := 𝓘(ℝ, V I)
private abbrev Metric (P : Type v) [TopologicalSpace P] [ChartedSpace (V I) P]
    [IsManifold (Model I) ∞ P] :=
  ContMDiffRiemannianMetric (Model I) ∞ (V I) (TangentSpace (M := P) (Model I))

/-- Pull back a native real-coordinate Riemannian metric along a
smooth diffeomorphism. -/
def diffeomorphPullbackRiemannianMetric
    (f : M ≃ₘ^∞⟮Model I, Model J⟯ N) (G : Metric (I := J) N) : Metric (I := I) M :=
  diffeomorphPullbackNativeMetric f G

set_option maxHeartbeats 3200000 in
/-- The pullback by a smooth diffeomorphism preserves positive scalar
curvature at corresponding points. -/
theorem diffeomorphPullbackRiemannianMetric_positive
    (f : M ≃ₘ^∞⟮Model I, Model J⟯ N) (G : Metric (I := J) N) (p : M)
    (hG : positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G (f p)) (chartAt (V J) (f p) (f p))) :
    positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix (diffeomorphPullbackRiemannianMetric f G) p)
      (chartAt (V I) p p) := by
  let a := f p
  let c := chartAt (V I) p
  let d := chartAt (V J) a
  let x := c p
  let F := d ∘ f ∘ c.symm
  let g := riemannianPreferredChartMatrix G a
  let G₀ := diffeomorphPullbackRiemannianMetric f G
  have hp : p ∈ c.source := mem_chart_source _ _
  have ha : f p ∈ d.source := mem_chart_source _ _
  have hx : x ∈ c.target := c.map_source hp
  have hFx : F x = d (f p) := congrArg (d ∘ f) (c.left_inv hp)
  have hN : (f ∘ c.symm) x = f p := congrArg f (c.left_inv hp)
  have hNear : ∀ᶠ z in 𝓝 x, f (c.symm z) ∈ d.source :=
    (f.continuous.continuousAt.comp (c.symm.continuousAt hx)).eventually
      (hN.symm ▸ d.open_source.eventually_mem ha)
  have hMetric : riemannianPreferredChartMatrix G₀ p =ᶠ[𝓝 x] coordinateMetricPullback g F := by
    filter_upwards [c.open_target.eventually_mem hx, hNear] with z hz hz'
    exact riemannianPreferredChartMatrix_pullback_of_tangent_isometry G₀ G f p a z hz hz'
      ((f.contMDiff _).mdifferentiableAt (by simp)) (fun _ _ => rfl)
  have hF : ContDiffAt ℝ ∞ F x := diffeomorphismChartMap_contDiffAt f p a p hp ha
  have hPD := riemannianMetricCoordinateMatrix_posDef G₀ p (ContinuousLinearEquiv.refl ℝ (V I)) x hx
  have hDet : IsUnit (coordinateMetricPullback g F x).det :=
    hMetric.self_of_nhds ▸ (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hDim : Fintype.card I = Fintype.card J := by
    have h := (f.mfderivToContinuousLinearEquiv (by simp) p).toLinearEquiv.finrank_eq
    change Module.finrank ℝ (V I) = Module.finrank ℝ (V J) at h
    simpa only [Module.finrank_fintype_fun_eq_card] using h
  obtain ⟨L, hL⟩ := exists_hasFDerivAt_equiv_of_coordinateMetricPullback_isUnit_det g F x hDim
    (hF.differentiableAt (by simp)) hDet
  have hSymm : ∀ᶠ z in 𝓝 (F x), ∀ i j, g z i j = g z j i := by
    have hIn : F x ∈ d.target := hFx.symm ▸ d.map_source ha
    filter_upwards [d.open_target.eventually_mem hIn] with z hz
    intro i j
    have hGz := riemannianMetricCoordinateMatrix_posDef G a (ContinuousLinearEquiv.refl ℝ (V J)) z hz
    change riemannianPreferredChartMatrix G a z i j = riemannianPreferredChartMatrix G a z j i
    simpa only [riemannianPreferredChartMatrix, Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hGz.isHermitian.eq j) i
  exact (positiveSmoothCoordinateMetricAt_congr hMetric).mpr
    (positiveSmoothCoordinateMetricAt_pullback g F x L hL hF (hFx.symm ▸ hG) hSymm)

end

end Uniruledness.AbelianCover
