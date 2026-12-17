import Uniruledness.AbelianCover.SmoothRangeProjection
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-! Differentials of a smooth immersion give a smooth orthogonal
projection model for its tangent bundle in its Euclidean ambient
space. This applies to compact manifolds with corners. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

set_option maxHeartbeats 4000000 in
/-- The Euclidean orthogonal projection onto the image tangent
space of a smooth immersion varies smoothly. -/
theorem contMDiff_starProjection_mfderiv_range_of_immersion
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hImm : ∀ x, Injective (mfderiv I 𝓘(ℝ, F) f x)) :
    ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun x => (mvfderiv I f x).toLinearMap.range.starProjection) := by
  intro x₀
  let T := inTangentCoordinates I 𝓘(ℝ, F) id f (mfderiv I 𝓘(ℝ, F) f) x₀
  have hT : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞ T x₀ :=
    (hf x₀).mfderiv_const (by simp)
  have hAtChart (x : M) (hx : x ∈ (chartAt H x₀).source) :
      (T x).toLinearMap.range = (mvfderiv I f x).toLinearMap.range := by
    have hx' : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
    have hInv := isInvertible_mfderivWithin_extChartAt_symm ((extChartAt I x₀).map_source hx')
    have hOut : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) (f x₀)) (f x) =
        ContinuousLinearMap.id ℝ F := by
      rw [show ((extChartAt 𝓘(ℝ, F) (f x₀)) : F → F) = id from rfl, mfderiv_id]
      rfl
    change (inTangentCoordinates I 𝓘(ℝ, F) id f (mfderiv I 𝓘(ℝ, F) f) x₀ x).toLinearMap.range = _
    rw [inTangentCoordinates_eq_mfderiv_comp_abuse (f := id) (g := f) (ϕ := mfderiv I 𝓘(ℝ, F) f)
      (x₀ := x₀) (x := x) hx (by simp), hOut]
    let A : E →L[ℝ] F := mvfderiv I f x
    let B : E →L[ℝ] E := mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) (extChartAt I x₀ x)
    change ((ContinuousLinearMap.id ℝ F).comp (A.comp B)).toLinearMap.range = A.toLinearMap.range
    rw [ContinuousLinearMap.id_comp]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hInv.surjective)
  have he : ∀ᶠ x in 𝓝 x₀, (T x).toLinearMap.range = (mvfderiv I f x).toLinearMap.range :=
    Filter.Eventually.mono
      (show ∀ᶠ x in 𝓝 x₀, x ∈ (chartAt H x₀).source from
        (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))
      (fun x hx => hAtChart x hx)
  have hDim (x : M) : finrank ℝ (mvfderiv I f x).toLinearMap.range = finrank ℝ E :=
    (LinearEquiv.ofInjective (mvfderiv I f x).toLinearMap (hImm x)).finrank_eq.symm
  have hRank : ∀ᶠ x in 𝓝 x₀, finrank ℝ (T x).toLinearMap.range = finrank ℝ (T x₀).toLinearMap.range :=
    he.mono fun x hx =>
      (congrArg (fun R : Submodule ℝ F => finrank ℝ R) hx).trans
        ((hDim x).trans ((hDim x₀).symm.trans
          (congrArg (fun R : Submodule ℝ F => finrank ℝ R) (hAtChart x₀ (mem_chart_source H x₀)).symm)))
  apply (contMDiffAt_starProjection_range_of_locally_constant_rank hT hRank).congr_of_eventuallyEq
  filter_upwards [he] with x hx
  rw [hx]

/-- A compact smooth manifold has a smooth Euclidean projection
model whose analysis map is the differential of a Whitney
embedding. -/
theorem compactSmoothManifold_exists_immersed_tangent_projection [T2Space M] [CompactSpace M] :
    ∃ (n : ℕ) (e : M → EuclideanSpace ℝ (Fin n)),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e ∧ IsClosedEmbedding e ∧
      (∀ x, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e x)) ∧
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∞
        (fun x => (mvfderiv I e x).toLinearMap.range.starProjection) := by
  obtain ⟨n, e, he, hEmb, hImm⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  exact ⟨n, e, he, hEmb, hImm, contMDiff_starProjection_mfderiv_range_of_immersion he hImm⟩

end

end Uniruledness.AbelianCover
