import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! A homeomorphism covered by compatible smooth piece maps is a
diffeomorphism. Each piece may use its own model space. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E F G H M N P Q : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace P] [TopologicalSpace Q] {K L : Type}
  [TopologicalSpace K] [TopologicalSpace L] [ChartedSpace K P] [ChartedSpace L Q]
  {I : ModelWithCorners ℝ G K} {J : ModelWithCorners ℝ H L}

private abbrev Self (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

private theorem localDiffeomorph_from_open_piece
    {f : P → M} {g : M → N}
    (x : P) (hf : IsLocalDiffeomorphAt I (Self E) ∞ f x)
    (hg : IsLocalDiffeomorphAt I (Self F) ∞ (g ∘ f) x) :
    IsLocalDiffeomorphAt (Self E) (Self F) ∞ g (f x) := by
  obtain ⟨A, hx, hA⟩ := hf
  obtain ⟨B, hx', hB⟩ := hg
  have hAx : f x = A x := hA hx
  refine ⟨A.symm.trans B, ?_, ?_⟩
  · change f x ∈ A.target ∧ A.symm (f x) ∈ B.source
    refine ⟨hAx.symm ▸ A.map_source hx, ?_⟩
    have hLeft : A.symm (f x) = x := (congrArg A.symm hAx).trans (A.left_inv hx)
    exact hLeft.symm ▸ hx'
  · intro y hy
    have hY : y ∈ A.target := hy.1
    have hAY : f (A.symm y) = y := (hA (A.map_target hY)).trans (A.right_inv hY)
    change g y = B (A.symm y)
    exact (congrArg g hAY).symm.trans (hB hy.2)

/-- If a homeomorphism is a local diffeomorphism on two smooth
pieces which cover its domain, it is a global diffeomorphism. -/
theorem exists_diffeomorph_of_homeomorph_and_open_piece_maps
    (D : M ≃ₜ N) (f : P → M) (g : Q → M)
    (hf : IsLocalDiffeomorph I (Self E) ∞ f) (hg : IsLocalDiffeomorph J (Self E) ∞ g)
    (hfD : IsLocalDiffeomorph I (Self F) ∞ (D ∘ f)) (hgD : IsLocalDiffeomorph J (Self F) ∞ (D ∘ g))
    (hCover : ∀ z, z ∈ range f ∪ range g) :
    ∃ F : M ≃ₘ^∞⟮Self E, Self F⟯ N, ∀ z, F z = D z := by
  have hD : IsLocalDiffeomorph (Self E) (Self F) ∞ D := by
    intro z
    rcases hCover z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact localDiffeomorph_from_open_piece x (hf x) (hfD x)
    · exact localDiffeomorph_from_open_piece y (hg y) (hgD y)
  exact ⟨hD.diffeomorphOfBijective D.bijective, fun _ => rfl⟩

end

end Uniruledness.AbelianCover
