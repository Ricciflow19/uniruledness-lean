import Uniruledness.AbelianCover.BoundarylessInteriorAtlas

/-! Transfer open subsets and collar maps to the boundaryless
interior without changing their underlying points. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace W] [ChartedSpace H W]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ W]

/-- Regard an ambient open subset as an open subset of the interior. -/
def opensInBoundarylessInterior (U : Opens W) : Opens (manifoldInteriorOpen I (M := W)) :=
  ⟨Subtype.val ⁻¹' (U : Set W), U.2.preimage continuous_subtype_val⟩

/-- An ambient open subset lying in the interior is diffeomorphic to
its preimage in the boundaryless interior. -/
def boundarylessInterior_openSubsetDiffeomorph
    (U : Opens W) (hU : (U : Set W) ⊆ I.interior W) :
    letI := boundarylessInteriorChartedSpace I (M := W)
    U ≃ₘ^∞⟮I, 𝓘(ℝ, E)⟯ opensInBoundarylessInterior I U := by
  let := boundarylessInteriorChartedSpace I (M := W)
  let := boundarylessInterior_isManifold I (M := W)
  let U' := opensInBoundarylessInterior I U
  let f (x : U) : U' := ⟨⟨x.1, hU x.2⟩, x.2⟩
  let g (x : U') : U := ⟨x.1.1, x.2⟩
  refine
    { toFun := f
      invFun := g
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · apply (ContMDiff.subtypeVal_comp_iff U' f).mp
    apply (boundarylessInterior_contMDiff_into_iff I I (Subtype.val ∘ f)).mpr
    exact contMDiff_subtype_val
  · apply (ContMDiff.subtypeVal_comp_iff U g).mp
    exact (boundarylessInterior_contMDiff_inclusion I).comp contMDiff_subtype_val

/-- On underlying points the interior diffeomorphism is the identity. -/
@[simp] theorem boundarylessInterior_openSubsetDiffeomorph_val
    (U : Opens W) (hU : (U : Set W) ⊆ I.interior W) (x : U) :
    ((boundarylessInterior_openSubsetDiffeomorph I U hU x).1 : W) = x.1 := rfl

end

end Uniruledness.AbelianCover
