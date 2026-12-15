import Uniruledness.AbelianCover.ImmersedTangentProjection
import Uniruledness.AbelianCover.ProjectionSecondHomotopyObstruction

/-! A Whitney embedding provides the based Euclidean projection
family of the tangent bundle without choosing an ambient metric. -/

namespace Uniruledness.AbelianCover

open Bundle Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E H M J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Fintype J] [DecidableEq J]

/-- The differential of a Whitney embedding identifies every tangent
space with the range of a continuous Euclidean orthogonal projection.
At a chosen basepoint that range has an orthonormal frame. -/
theorem compactSmoothManifold_exists_based_tangent_projection (x₀ : M)
    (hJ : finrank ℝ E = Fintype.card J) :
    ∃ (n : ℕ) (P : BasedEuclideanProjectionFamily M (EuclideanSpace ℝ (Fin n)) x₀ J)
      (G : ∀ x, TangentSpace I x →ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
      Continuous (fun v : TangentBundle I M => G v.proj v.2) ∧
      (∀ x, Injective (G x)) ∧
      (∀ x, (G x).range = (P.projector x).toLinearMap.range) := by
  obtain ⟨n, e, he, _, hImm, hSmooth⟩ := compactSmoothManifold_exists_immersed_tangent_projection (I := I) (M := M)
  let F := EuclideanSpace ℝ (Fin n)
  let G (x : M) : TangentSpace I x →ₗ[ℝ] F := (mvfderiv I e x).toLinearMap
  let S (x : M) := (G x).range
  let P : C(M, F →L[ℝ] F) := ⟨fun x => (S x).starProjection, hSmooth.continuous⟩
  have hInj (x : M) : Injective (G x) := hImm x
  have hDim (x : M) : finrank ℝ (S x) = finrank ℝ E :=
    (LinearEquiv.ofInjective (G x) (hInj x)).finrank_eq.symm
  have hRange (x : M) : (P x).toLinearMap.range = S x := Submodule.range_starProjection _
  let b : OrthonormalBasis J ℝ (S x₀) :=
    (stdOrthonormalBasis ℝ (S x₀)).reindex ((finCongr ((hDim x₀).trans hJ)).trans (Fintype.equivFin J).symm)
  let frame : J → F := fun i => (b i : F)
  have hOrtho : Orthonormal ℝ frame := b.orthonormal.comp_linearIsometry (S x₀).subtypeₗᵢ
  have hSpan : Submodule.span ℝ (range frame) = S x₀ := by
    change Submodule.span ℝ (range ((S x₀).subtype ∘ b)) = _
    rw [range_comp, ← Submodule.map_span, ← OrthonormalBasis.coe_toBasis, Basis.span_eq,
      Submodule.map_subtype_top]
  refine ⟨n, ⟨P, ?_, fun x => (congrArg (fun U : Submodule ℝ F => finrank ℝ U) (hRange x)).trans
    ((hDim x).trans hJ), frame, hOrtho, hSpan.trans (hRange x₀).symm⟩, G, ?_, hInj, fun x => (hRange x).symm⟩
  · intro x v
    exact (S x).starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  · exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.comp
      (he.continuous_tangentMap (by simp : (1 : ℕ∞ω) ≤ ∞)))

end

end Uniruledness.AbelianCover
