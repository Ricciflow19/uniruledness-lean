import Uniruledness.AbelianCover.InteriorOrientedCircleTube

/-! An already embedded circle has a framed tube without
moving its core, so a marked belt intersection is retained. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

local instance framedTubeOfOrientedCircleDim : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

private abbrev Euc (r : ℕ) := EuclideanSpace ℝ (Fin r)

variable {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M] [T2Space M]

/-- Frame a smooth immersed embedding in the interior of
an oriented compact manifold, retaining its actual core. -/
theorem exists_framed_tube_of_oriented_embedded_circle
    {r : ℕ} (hr : 1 < r)
    (J : ModelWithCorners ℝ (Euc (r + 1)) H) [IsManifold J ∞ M]
    (hOriented : PositiveJacobianAtlas J M)
    (g : C(Circle, M)) (hg : ContMDiff (𝓡 1) J ∞ g) (hInj : Injective g)
    (hImm : ∀ z, Injective (mfderiv (𝓡 1) J g z)) (hInside : ∀ z, g z ∈ J.interior M) :
    ∃ R > 0, ∃ tube : OpenPartialHomeomorph (Circle × Euc r) M,
      tube.source = univ ×ˢ ball (0 : Euc r) R ∧
      (∀ z, tube (z, 0) = g z) ∧ tube.target ⊆ J.interior M ∧
      ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, Euc r)) J ∞ tube tube.source ∧
      ContMDiffOn J ((𝓡 1).prod 𝓘(ℝ, Euc r)) ∞ tube.symm tube.target := by
  let : Nonempty M := ⟨g 1⟩
  obtain ⟨k, e, he, _, heImm⟩ := exists_embedding_euclidean_of_compact (I := J) (M := M)
  obtain ⟨b, hb, hSpan⟩ := exists_oriented_circle_projected_normal_frame hOriented hr rfl hg hImm he heImm
  exact interiorSphere_exists_framed_tube_from_projected_normal_frame J
    (by rw [finrank_euclideanSpace_fin]; omega) (1 : Circle) g hInside hg hInj hImm he heImm b hb hSpan

end

end Uniruledness.AbelianCover
