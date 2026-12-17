import Uniruledness.AbelianCover.InteriorNearestPointRetraction
import Uniruledness.AbelianCover.CompactManifoldSmoothEmbeddingApprox

/-! General position inside the interior of a compact manifold with
corners, with the entire homotopy staying in the interior. -/

namespace Uniruledness.AbelianCover

open Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D F H X M : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ, D) ∞ X]
  [CompactSpace X] [SecondCountableTopology X] [T2Space X]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ F H) [IsManifold I ∞ M]
  [CompactSpace M] [Nonempty M] [T2Space M] [Nonempty (manifoldInteriorOpen I (M := M))]

set_option maxHeartbeats 4900000 in
/-- A map into the interior of a compact manifold with corners is
homotopic there to a smooth immersed embedding when the dimension
of the target is greater than twice that of the source. -/
theorem interior_exists_immersed_embedding_homotopic
    (f : C(X, manifoldInteriorOpen I (M := M))) (hDim : 2 * finrank ℝ D < finrank ℝ F) :
    letI : ChartedSpace F (manifoldInteriorOpen I (M := M)) := boundarylessInteriorChartedSpace I
    ∃ g : C(X, manifoldInteriorOpen I (M := M)), ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ g ∧ IsClosedEmbedding g ∧
      (∀ x, Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) g x)) ∧ f.Homotopic g := by
  let : ChartedSpace F (manifoldInteriorOpen I (M := M)) := boundarylessInteriorChartedSpace I
  have : IsManifold 𝓘(ℝ, F) ∞ (manifoldInteriorOpen I (M := M)) := boundarylessInterior_isManifold I
  obtain ⟨k, e, he, hEmb, hImm⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  let E := EuclideanSpace ℝ (Fin k)
  let e' : C(M, E) := ⟨e, he.continuous⟩
  let j : C(manifoldInteriorOpen I (M := M), M) := ⟨Subtype.val, continuous_subtype_val⟩
  let h : C(X, E) := e'.comp (j.comp f)
  let r := interiorNearestPoint I e'
  obtain ⟨U, hU, hImage, hr, hSub⟩ := interiorNearestPoint_smooth_submersion_on_neighborhood I e' he hEmb.injective hImm
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (Nat.zero_le _ |>.trans_lt hDim)
  let m := Classical.choice (inferInstance : Nonempty M)
  have : Nontrivial (TangentSpace I m) := ‹Nontrivial F›
  have : Nontrivial E := (hImm m).nontrivial
  exact compactSource_exists_immersed_embedding_homotopic_of_submersion (F := F)
    f h hU (fun _ ⟨x, hx⟩ => hx ▸ hImage (mem_range_self (f x))) r hr hSub
    (fun x => interiorNearestPoint_leftInverse I e' hEmb.injective (f x)) hDim

/-- In the original manifold-with-corners model, a continuous
interior-valued map has a smooth closed immersed embedding
representative, with an interior-valued homotopy. -/
theorem exists_interior_immersed_embedding_homotopic
    (f : C(X, M)) (hf : ∀ x, f x ∈ I.interior M)
    (hDim : 2 * finrank ℝ D < finrank ℝ F) :
    ∃ g : C(X, M), ContMDiff 𝓘(ℝ, D) I ∞ g ∧ IsClosedEmbedding g ∧
      (∀ x, Injective (mfderiv 𝓘(ℝ, D) I g x)) ∧
      ∃ H : f.Homotopy g, ∀ z, H z ∈ I.interior M := by
  let : ChartedSpace F (manifoldInteriorOpen I (M := M)) := boundarylessInteriorChartedSpace I
  have : IsManifold 𝓘(ℝ, F) ∞ (manifoldInteriorOpen I (M := M)) := boundarylessInterior_isManifold I
  let f' : C(X, manifoldInteriorOpen I (M := M)) := ⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩
  let j : C(manifoldInteriorOpen I (M := M), M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨g', hg', hEmb', hImm', ⟨H⟩⟩ := interior_exists_immersed_embedding_homotopic I f' hDim
  let g := j.comp g'
  have hj : ContMDiff 𝓘(ℝ, F) I ∞ j := boundarylessInterior_contMDiff_inclusion I
  refine ⟨g, hj.comp hg', g.continuous.isClosedEmbedding (Subtype.val_injective.comp hEmb'.injective),
    fun x => ?_, ⟨(ContinuousMap.Homotopy.refl j).comp H, fun z => (H z).property⟩⟩
  change Injective (mfderiv 𝓘(ℝ, D) I (j ∘ g') x)
  rw [mfderiv_comp x ((hj (g' x)).mdifferentiableAt (by simp)) ((hg' x).mdifferentiableAt (by simp))]
  change Injective ((mfderiv 𝓘(ℝ, F) I Subtype.val (g' x)).comp (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) g' x))
  rw [boundarylessInterior_mfderiv_inclusion I (g' x)]
  exact hImm' x

end

end Uniruledness.AbelianCover
