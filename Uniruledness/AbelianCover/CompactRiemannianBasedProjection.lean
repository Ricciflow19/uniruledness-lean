import Uniruledness.AbelianCover.CompactRiemannianBundleProjection
import Uniruledness.AbelianCover.ProjectionSecondHomotopyObstruction

/-! The projection model of a compact bundle can be based at an
orthonormal frame with any index type of the correct cardinality. -/

namespace Uniruledness.AbelianCover

open Bundle Function Module Set

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {V : X → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace E V)] [FiberBundle E V] [VectorBundle ℝ E V]
  [IsContinuousRiemannianBundle E V]
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Analysis in finitely many sections gives a continuous fiberwise
injection into a based Euclidean projection family. -/
theorem compactRiemannianVectorBundle_exists_based_projection_family
    (x₀ : X) (hJ : Module.finrank ℝ E = Fintype.card J) :
    ∃ (n : ℕ) (P : BasedEuclideanProjectionFamily X (EuclideanSpace ℝ (Fin n)) x₀ J)
      (G : ∀ x, V x →ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
        Continuous (fun v : TotalSpace E V => G v.proj v.2) ∧
        (∀ x, Injective (G x)) ∧
        (∀ x, (G x).range = (P.projector x).toLinearMap.range) := by
  obtain ⟨n, s, p, hs, hInj, hIdem, hRange, hRank⟩ :=
    compactRiemannianVectorBundle_exists_projection_family (F := E) (V := V)
  let S := (p x₀).toLinearMap.range
  let b : OrthonormalBasis J ℝ S :=
    (stdOrthonormalBasis ℝ S).reindex ((finCongr ((hRank x₀).trans hJ)).trans (Fintype.equivFin J).symm)
  let f : J → EuclideanSpace ℝ (Fin n) := fun j => (b j : EuclideanSpace ℝ (Fin n))
  have hOrtho : Orthonormal ℝ f := by
    change Orthonormal ℝ (S.subtypeₗᵢ ∘ b)
    exact b.orthonormal.comp_linearIsometry S.subtypeₗᵢ
  have hSpan : Submodule.span ℝ (range f) = S := by
    change Submodule.span ℝ (range (S.subtype ∘ b)) = S
    rw [range_comp, ← Submodule.map_span, ← OrthonormalBasis.coe_toBasis, Basis.span_eq,
      Submodule.map_subtype_top]
  refine ⟨n, ⟨p, hIdem, fun x => (hRank x).trans hJ, f, hOrtho, hSpan⟩, bundleSectionAnalysis s,
    ?_, hInj, fun x => (hRange x).symm⟩
  exact continuous_bundleSectionAnalysis s hs (fun v : TotalSpace E V => v.proj)
    (FiberBundle.continuous_proj E V) (fun v : TotalSpace E V => v.2)
    (continuous_id : Continuous (id : TotalSpace E V → TotalSpace E V))

end

end Uniruledness.AbelianCover
