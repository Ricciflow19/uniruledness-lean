import Uniruledness.AbelianCover.DisjointInteriorCircleEmbeddings
import Uniruledness.AbelianCover.FramedTubeShrink

/-! A finite family of circle maps in an oriented collared manifold
has simultaneous representatives with disjoint framed tubes. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

local instance disjointFramedCircleTubes_coreDim : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

variable {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth embedded circle together with its open framed tube,
wholly contained in the interior. -/
structure FramedInteriorCircleTube {n : ℕ} (J : ModelWithCorners ℝ (Euc n) H) (M : Type)
    [TopologicalSpace M] [ChartedSpace H M] (r : ℕ) where
  core : C(Circle, M)
  radius : ℝ
  radius_pos : 0 < radius
  tube : OpenPartialHomeomorph (Circle × Euc r) M
  tube_source : tube.source = univ ×ˢ ball (0 : Euc r) radius
  tube_core : ∀ z, tube (z, 0) = core z
  interior : tube.target ⊆ J.interior M
  smooth : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, Euc r)) J ∞ tube tube.source
  inv_smooth : ContMDiffOn J ((𝓡 1).prod 𝓘(ℝ, Euc r)) ∞ tube.symm tube.target

set_option maxHeartbeats 7600000 in
/-- Every finite family of circle maps into an oriented compact
collared manifold admits simultaneous interior framed representatives
whose tube targets are pairwise disjoint. -/
theorem exists_disjoint_framed_circle_tubes_of_oriented_collar
    {ι : Type} [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    {r : ℕ} (hr : 1 < r)
    (J : ModelWithCorners ℝ (Euc (r + 1)) H) [IsManifold J ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]
    (hOrient : PositiveJacobianAtlas J M)
    {B : Type*} [TopologicalSpace B] [CompactSpace B]
    (U : Opens M) (E : (B × Set.Ico (0 : ℝ) 1) ≃ₜ U)
    (hBoundary : J.boundary M ⊆ U)
    (hPositive : ∀ b t, 0 < t.val → (E (b, t)).val ∈ J.interior M)
    (f : ι → C(Circle, M)) :
    ∃ F : ι → FramedInteriorCircleTube J M r, (∀ i, (f i).Homotopic (F i).core) ∧
      Pairwise (fun i j => Disjoint (F i).tube.target (F j).tube.target) := by
  have hDim : 2 < finrank ℝ (Euc (r + 1)) := by rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨g, hHom, hg, hInj, hImm, hInt, hDisj⟩ :=
    exists_disjoint_homotopic_interior_circle_embeddings J U E hBoundary hPositive hDim f
  obtain ⟨O, hO, hOD⟩ := exists_disjoint_open_neighborhoods_of_finite_closed_family
    (fun i => range (g i)) (fun i => (isCompact_range (g i).continuous).isClosed) hDisj
  obtain ⟨W, w, hw, _, hWImm⟩ := exists_embedding_euclidean_of_compact (I := J) (M := M)
  have hTube (i : ι) : ∃ F : FramedInteriorCircleTube J M r, F.core = g i ∧ F.tube.target ⊆ O i := by
    obtain ⟨b, hb, hSpan⟩ := exists_oriented_circle_projected_normal_frame hOrient hr rfl (hg i) (hImm i) hw hWImm
    obtain ⟨R, hR, tube, hS, hCore, hInside, hs, hsi⟩ :=
      interiorSphere_exists_framed_tube_from_projected_normal_frame J
        (by rw [finrank_euclideanSpace_fin]; omega) (1 : Circle) (g i) (hInt i)
        (hg i) (hInj i) (hImm i) hw hWImm b hb hSpan
    have hCoreO (p : Circle) : tube (p, 0) ∈ O i := hCore p ▸ (hO i).2 (mem_range_self p)
    obtain ⟨δ, hδ, hδR, t, ht, htO, htT, he, hei⟩ :=
      exists_tube_restriction_into_open tube hR hS (hO i).1 hCoreO
    have hSub : t.source ⊆ tube.source := by
      rw [ht, hS]
      exact prod_mono_right (ball_subset_ball hδR.le)
    exact ⟨{ core := g i, radius := δ, radius_pos := hδ, tube := t,
             tube_source := ht, tube_core := fun p => (congrFun he (p, 0)).trans (hCore p),
             interior := htT.trans hInside, smooth := he.symm ▸ hs.mono hSub,
             inv_smooth := hei.symm ▸ hsi.mono htT },
      rfl, htO⟩
  choose F hF hFO using hTube
  exact ⟨F, fun i => (hF i).symm ▸ hHom i, fun i j hij => (hOD hij).mono (hFO i) (hFO j)⟩

end

end Uniruledness.AbelianCover
