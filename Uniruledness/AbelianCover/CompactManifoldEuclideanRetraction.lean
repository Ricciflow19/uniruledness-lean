import Uniruledness.AbelianCover.SmoothRetractionSubmersion
import Uniruledness.AbelianCover.RealLinearManifoldModel
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-! A compact smooth manifold with any finite-dimensional
real model has a smooth Euclidean neighborhood retraction. -/

namespace Uniruledness.AbelianCover

open Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {F M : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

set_option maxHeartbeats 4900000 in
/-- A compact smooth manifold is smoothly embedded in
Euclidean space, with a submersive smooth retraction on an
open neighborhood of the image. -/
theorem exists_euclidean_submersive_retraction_of_compact_manifold :
    ∃ n : ℕ, let E := EuclideanSpace ℝ (Fin n)
      ∃ (j : C(M, E)) (V : Set E) (r : E → M),
        ContMDiff (Model F) (Model E) ∞ j ∧ IsClosedEmbedding j ∧ IsOpen V ∧ range j ⊆ V ∧
        ContMDiffOn (Model E) (Model F) ∞ r V ∧
        (∀ x, r (j x) = x) ∧ ∀ y ∈ V, Surjective (mfderiv (Model E) (Model F) r y) := by
  let F' := EuclideanSpace ℝ (Fin (finrank ℝ F))
  let L : F ≃L[ℝ] F' := toEuclidean
  let : ChartedSpace F' M := realLinearChartedSpace (M := M) L
  let : IsManifold (Model F') ∞ M := realLinearChartedSpace_isManifold (M := M) L
  have hTo : ContMDiff (Model F) (Model F') ∞ (id : M → M) :=
    contMDiff_id_to_realLinearChartedSpace (M := M) L
  have hFrom : ContMDiff (Model F') (Model F) ∞ (id : M → M) :=
    contMDiff_id_from_realLinearChartedSpace (M := M) L
  have hFromSub (x : M) : Surjective (mfderiv (Model F') (Model F) (id : M → M) x) := by
    have h := mfderiv_comp x ((hFrom x).mdifferentiableAt (by simp))
      ((hTo x).mdifferentiableAt (by simp))
    rw [id_comp, mfderiv_id] at h
    intro v
    exact ⟨mfderiv (Model F) (Model F') (id : M → M) x v,
      (congrArg (fun D : F →L[ℝ] F => D v) h).symm⟩
  obtain ⟨n, e, he', hEmb, hImm⟩ :=
    exists_embedding_euclidean_of_compact (I := Model F') (M := M)
  let E := EuclideanSpace ℝ (Fin n)
  let j : C(M, E) := ⟨e, he'.continuous⟩
  let r := compactNearestPoint j
  obtain ⟨V, hV, hImage, hr', hSub'⟩ :=
    compact_immersion_nearestPoint_smooth_submersion_on_neighborhood j he' hEmb.injective hImm
  have he : ContMDiff (Model F) (Model E) ∞ j := he'.comp hTo
  have hr : ContMDiffOn (Model E) (Model F) ∞ r V := hFrom.comp_contMDiffOn hr'
  have hSub (y : E) (hy : y ∈ V) : Surjective (mfderiv (Model E) (Model F) r y) := by
    have h := mfderiv_comp y ((hFrom (r y)).mdifferentiableAt (by simp))
      ((hr'.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp))
    change mfderiv (Model E) (Model F) r y = _ at h
    rw [h]
    exact (hFromSub (r y)).comp (hSub' y hy)
  exact ⟨n, j, V, r, he, hEmb, hV, hImage, hr,
    compactNearestPoint_leftInverse j hEmb.injective, hSub⟩

end

end Uniruledness.AbelianCover
