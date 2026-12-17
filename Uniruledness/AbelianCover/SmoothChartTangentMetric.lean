import Uniruledness.AbelianCover.RiemannianTangentIsometryCoordinates

/-! Native tangent pairings of metrics constructed in auxiliary charts. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {I M : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev V (I : Type*) := I → ℝ
private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)

/-- When the preferred matrix is a pullback from a smooth chart,
the native metric pairs tangent vectors using that chart's derivative
and the original coordinate coefficients. -/
theorem riemannian_inner_eq_smoothChart_pair
    (G : ContMDiffRiemannianMetric (Model I) ∞ (V I) (TangentSpace (M := M) (Model I)))
    (c : OpenPartialHomeomorph M (V I)) (q : M) (hq : q ∈ c.source)
    (hc : ContMDiffOn (Model I) (Model I) ∞ c c.source)
    (g : V I → Matrix I I ℝ)
    (hEq : riemannianPreferredChartMatrix G q (chartAt (V I) q q) =
      coordinateMetricPullback g (c ∘ (chartAt (V I) q).symm) (chartAt (V I) q q))
    (u w : V I) :
    let D := mfderiv (Model I) (Model I) c q
    G.inner q u w = (D u) ⬝ᵥ (g (c q) *ᵥ (D w)) := by
  let d := chartAt (V I) q
  let x := d q
  have hqD : q ∈ d.source := mem_chart_source _ _
  have hxD : x ∈ d.target := d.map_source hqD
  have hBase : d.symm x = q := d.left_inv hqD
  let A : V I →L[ℝ] V I := mfderiv (Model I) (Model I) d.symm x
  let L : V I →L[ℝ] V I := mfderiv (Model I) (Model I) d q
  let D : V I →L[ℝ] V I := mfderiv (Model I) (Model I) c q
  have hInv : A.comp L = ContinuousLinearMap.id ℝ (V I) := by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := Model I) (x := q) (y := q)
      (by simpa only [extChartAt_source] using hqD)
    simp only [range_id, mfderivWithin_univ, extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id] at h
    exact h
  have hAL (v : V I) : A (L v) = v := congrArg (fun L' : V I →L[ℝ] V I => L' v) hInv
  have hc' : MDifferentiableAt (Model I) (Model I) c (d.symm x) := by
    rw [hBase]
    exact (hc.contMDiffAt (c.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt (Model I) (Model I) d.symm x :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hxD
  have hD : fderiv ℝ (c ∘ d.symm) x = D.comp A := by
    have h := mfderiv_comp x hc' hd'
    have h' : (mfderiv (Model I) (Model I) (c ∘ d.symm) x : V I →L[ℝ] V I) =
        (mfderiv (Model I) (Model I) c (d.symm x) : V I →L[ℝ] V I).comp A := h
    refine (mfderiv_eq_fderiv (f := c ∘ d.symm) (x := x)).symm.trans (h'.trans ?_)
    exact congrArg (fun T : V I →L[ℝ] V I => T.comp A) (mfderiv_congr_point hBase)
  have h := realMetricCoordinateMatrix_pair_chartInverse G q x (L u) (L w) hxD
  change (L u) ⬝ᵥ (riemannianPreferredChartMatrix G q x *ᵥ L w) =
    G.inner (d.symm x) (A (L u)) (A (L w)) at h
  change riemannianPreferredChartMatrix G q x = coordinateMetricPullback g (c ∘ d.symm) x at hEq
  rw [hEq, coordinateMetricPullback_pair, hD, hBase, hAL, hAL] at h
  change G.inner q u w = D u ⬝ᵥ (g (c q) *ᵥ D w)
  simpa only [ContinuousLinearMap.comp_apply, hAL, Function.comp_apply, hBase] using h.symm

end

end Uniruledness.AbelianCover
