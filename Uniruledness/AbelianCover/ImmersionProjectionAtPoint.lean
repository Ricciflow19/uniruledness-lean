import Uniruledness.AbelianCover.ImmersedBasedTangentProjection

/-! A prescribed Euclidean immersion gives a based tangent
projection family at any chosen point. -/

namespace Uniruledness.AbelianCover

open Bundle Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D X E J : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ, D) ∞ X]
  [Fintype J] [DecidableEq J]

/-- The tangent ranges of a given smooth immersion form the
projector of a based Euclidean projection family. -/
theorem exists_based_tangent_projection_of_immersion
    (hJ : finrank ℝ D = Fintype.card J) (e : X → E)
    (he : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ e)
    (hImm : ∀ x, Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, E) e x)) (x₀ : X) :
    ∃ P : BasedEuclideanProjectionFamily X E x₀ J,
      ∀ x, (P.projector x).toLinearMap.range = (mvfderiv 𝓘(ℝ, D) e x).toLinearMap.range := by
  let S (x : X) := (mvfderiv 𝓘(ℝ, D) e x).toLinearMap.range
  have hSm := contMDiff_starProjection_mfderiv_range_of_immersion he hImm
  let P : C(X, E →L[ℝ] E) := ⟨fun x => (S x).starProjection, hSm.continuous⟩
  have hDim (x : X) : finrank ℝ (S x) = finrank ℝ D :=
    (LinearEquiv.ofInjective (mvfderiv 𝓘(ℝ, D) e x).toLinearMap (hImm x)).finrank_eq.symm
  have hRange (x : X) : (P x).toLinearMap.range = S x := Submodule.range_starProjection _
  let b : OrthonormalBasis J ℝ (S x₀) :=
    (stdOrthonormalBasis ℝ (S x₀)).reindex ((finCongr ((hDim x₀).trans hJ)).trans (Fintype.equivFin J).symm)
  let frame : J → E := fun i => (b i : E)
  have hOrtho : Orthonormal ℝ frame := b.orthonormal.comp_linearIsometry (S x₀).subtypeₗᵢ
  have hSpan : Submodule.span ℝ (range frame) = S x₀ := by
    change Submodule.span ℝ (range ((S x₀).subtype ∘ b)) = _
    rw [range_comp, ← Submodule.map_span, ← OrthonormalBasis.coe_toBasis, Basis.span_eq,
      Submodule.map_subtype_top]
  refine ⟨⟨P, ?_, fun x => (congrArg (fun U : Submodule ℝ E => finrank ℝ U) (hRange x)).trans
    ((hDim x).trans hJ), frame, hOrtho, hSpan.trans (hRange x₀).symm⟩, hRange⟩
  intro x v
  exact (S x).starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)

end

end Uniruledness.AbelianCover
