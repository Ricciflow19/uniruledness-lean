import Uniruledness.AbelianCover.InteriorSmoothEmbeddingApprox
import Uniruledness.AbelianCover.BoundaryCollarPushIntoInterior

/-! A projected tangent frame survives passage from a continuous
interior representative to a smooth embedded representative. -/

namespace Uniruledness.AbelianCover

open Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D F H X M E ι : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MetricSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ, D) ∞ X]
  [CompactSpace X] [SecondCountableTopology X]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ F H) [IsManifold I ∞ M]
  [CompactSpace M] [Nonempty M] [T2Space M] [Nonempty (manifoldInteriorOpen I (M := M))]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]

/-- A continuous interior map with a framed pullback of a fixed-rank
projection has a smooth immersed embedded representative with a
transported frame. The homotopy stays in the interior. -/
theorem exists_interior_framed_immersed_embedding_homotopic
    (f : C(X, M)) (hf : ∀ x, f x ∈ I.interior M)
    (hDim : 2 * finrank ℝ D < finrank ℝ F)
    (P : C(M, E →L[ℝ] E)) (hP : ∀ y v, P y (P y v) = P y v)
    (hRank : ∀ y, finrank ℝ (P y).range = Fintype.card ι)
    (b : C(X, ι → E)) (hB : ∀ x, Orthonormal ℝ (b x))
    (hFix : ∀ x i, P (f x) (b x i) = b x i) :
    ∃ (g : C(X, M)) (c : C(X, ι → E)), ContMDiff 𝓘(ℝ, D) I ∞ g ∧ IsClosedEmbedding g ∧
      (∀ x, Injective (mfderiv 𝓘(ℝ, D) I g x)) ∧ (∀ x, Orthonormal ℝ (c x)) ∧
      (∀ x, Submodule.span ℝ (range (c x)) = (P (g x)).range) ∧
      ∃ H : f.Homotopy g, ∀ z, H z ∈ I.interior M := by
  obtain ⟨g, hg, hEmb, hImm, H, hInt⟩ := exists_interior_immersed_embedding_homotopic I f hf hDim
  let H' : f.HomotopyRel g ∅ := { toHomotopy := H, prop' := fun _ _ hx => False.elim hx }
  obtain ⟨c, _, hOrtho, hSpan⟩ := continuous_projectionFrame_transport_of_homotopyRel H' P hP hRank b hB hFix
  exact ⟨g, c, hg, hEmb, hImm, hOrtho, hSpan, H, hInt⟩

omit [Nonempty (manifoldInteriorOpen I (M := M))] in
/-- A compact full boundary collar allows an arbitrary framed map
to be moved off the boundary and then to a smooth immersed embedding.
The resulting representative lies in the interior. -/
theorem exists_framed_immersed_embedding_homotopic_of_full_boundary_collar
    {B : Type*} [TopologicalSpace B] [CompactSpace B]
    (U : TopologicalSpace.Opens M) (e : (B × Set.Ico (0 : ℝ) 1) ≃ₜ U)
    (hBoundary : I.boundary M ⊆ U) (hPositive : ∀ b t, 0 < t.val → (e (b, t)).val ∈ I.interior M)
    (f : C(X, M)) (hDim : 2 * finrank ℝ D < finrank ℝ F)
    (P : C(M, E →L[ℝ] E)) (hP : ∀ y v, P y (P y v) = P y v)
    (hRank : ∀ y, finrank ℝ (P y).range = Fintype.card ι)
    (b : C(X, ι → E)) (hB : ∀ x, Orthonormal ℝ (b x))
    (hFix : ∀ x i, P (f x) (b x i) = b x i) :
    ∃ (g : C(X, M)) (c : C(X, ι → E)), ContMDiff 𝓘(ℝ, D) I ∞ g ∧ IsClosedEmbedding g ∧
      (∀ x, Injective (mfderiv 𝓘(ℝ, D) I g x)) ∧ (∀ x, g x ∈ I.interior M) ∧
      (∀ x, Orthonormal ℝ (c x)) ∧ (∀ x, Submodule.span ℝ (range (c x)) = (P (g x)).range) ∧
      f.Homotopic g := by
  have hBdy : (I.interior M)ᶜ ⊆ U := (I.compl_interior (M := M)) ▸ hBoundary
  obtain ⟨r, hr, hrInt⟩ := exists_homotopy_push_full_boundary_collar (I.interior M) U e hBdy hPositive
  let m := Classical.choice (inferInstance : Nonempty M)
  have : Nonempty (manifoldInteriorOpen I (M := M)) := ⟨⟨r m, hrInt m⟩⟩
  let f' := r.comp f
  have H₀ : f.Homotopic f' := by
    simpa [f'] using hr.comp (ContinuousMap.Homotopic.refl f)
  obtain ⟨g, hg, hEmb, hImm, H₁, hInside⟩ :=
    exists_interior_immersed_embedding_homotopic I f' (fun x => hrInt (f x)) hDim
  obtain ⟨H⟩ := H₀.trans ⟨H₁⟩
  let H' : f.HomotopyRel g ∅ := { toHomotopy := H, prop' := fun _ _ hx => False.elim hx }
  obtain ⟨c, _, hOrtho, hSpan⟩ := continuous_projectionFrame_transport_of_homotopyRel H' P hP hRank b hB hFix
  have hInt (x : X) : g x ∈ I.interior M := H₁.apply_one x ▸ hInside (1, x)
  exact ⟨g, c, hg, hEmb, hImm, hInt, hOrtho, hSpan, ⟨H⟩⟩

end

end Uniruledness.AbelianCover
