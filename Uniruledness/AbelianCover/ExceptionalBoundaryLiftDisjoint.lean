import Uniruledness.AbelianCover.ExceptionalSheetDeckPermutation

/-!
# Distinct lifts of the exceptional boundary are disjoint
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalDistinctLiftIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Any two distinct lifts of the integral exceptional boundary to
the explicit normalization have disjoint ranges. -/
theorem hBranchExceptionalBoundaryLift_disjoint {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3)
    {s t : ExceptionalBoundaryLift K} (hne : s ≠ t) :
    Disjoint (Set.range s.val) (Set.range t.val) := by
  let A := rayBoundary K 0
  let a := rayBoundaryInclusion K 0
  let p := toricKummerCoverMap K (hBranchRatio K)
  let G := ULift.{u} CoverCharacter
  let F := fun _ : G => A
  let h := hBranchNormalization_boundaryGlobalSplit K hξ hω
  let q := h.choose.inv ≫ pullback.snd a p
  letI : IsClosedImmersion a := rayBoundaryInclusion_isClosedImmersion K 0
  letI : IsClosedImmersion q := inferInstanceAs (IsClosedImmersion (h.choose.inv ≫ pullback.snd a p))
  let E := hBranchExceptionalSheetEquiv K hξ hω
  obtain ⟨i, rfl⟩ := E.surjective s
  obtain ⟨j, rfl⟩ := E.surjective t
  exact (closedSplitUnion_sheetData F q).2 (fun eq => hne (congrArg E eq))

end

end Uniruledness.AbelianCover
