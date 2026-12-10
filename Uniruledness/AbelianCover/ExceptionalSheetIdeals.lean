import Uniruledness.AbelianCover.ExplicitBoundaryClosedSheets

/-!
# Comaximal ideals of the exceptional sheets
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TopologicalSpace Uniruledness.AppendixA

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Closed subschemes with disjoint images have comaximal ideal sheaves. -/
theorem closedImmersion_ker_sup_eq_top_of_disjoint {X Y Z : Scheme.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsClosedImmersion f] [IsClosedImmersion g]
    (h : Disjoint (Set.range f) (Set.range g)) :
    f.ker ⊔ g.ker = ⊤ := by
  apply Scheme.IdealSheafData.support_eq_bot_iff.mp
  apply TopologicalSpace.Closeds.ext
  rw [Scheme.IdealSheafData.support_sup]
  change ((f.ker.support : Set Z) ∩ (g.ker.support : Set Z)) = ∅
  rw [Scheme.Hom.support_ker f, Scheme.Hom.support_ker g,
    f.isClosedEmbedding.isClosed_range.closure_eq, g.isClosedEmbedding.isClosed_range.closure_eq]
  exact Set.disjoint_iff_inter_eq_empty.mp h

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalSheetIdealBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

/-- Each exceptional copy of the ray-zero boundary has ideal
comaximal with the ideals of the other copies in the actual cover. -/
theorem hBranchNormalization_exceptionalSheetIdeals {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z),
      (∀ c, IsClosedImmersion (s c)) ∧
      (∀ c, s c ≫ p = rayBoundaryInclusion K 0) ∧
      Pairwise (fun c d => (s c).ker ⊔ (s d).ker = ⊤) := by
  obtain ⟨s, hClosed, hBase, hDisjoint⟩ := hBranchNormalization_boundaryClosedSheets K hζ hω
  refine ⟨s, hClosed, hBase, ?_⟩
  intro c d hcd
  letI := hClosed c
  letI := hClosed d
  exact closedImmersion_ker_sup_eq_top_of_disjoint (s c) (s d) (hDisjoint hcd)

end Uniruledness.AbelianCover
