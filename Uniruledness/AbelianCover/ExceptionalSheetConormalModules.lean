import Uniruledness.AbelianCover.ClosedSubschemeIdealOffSupport
import Uniruledness.AbelianCover.ExceptionalWallCrossIdeals
import Uniruledness.AbelianCover.ExceptionalWallIdealSelfComparison
import Uniruledness.AbelianCover.NormalizationBoundaryIdealPullback

/-!
# The conormal ideal on each entire exceptional sheet
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalConormalBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 6100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Along an entire exceptional sheet the sheet's own defining ideal
pulls back from the base boundary, and the other defining ideals
restrict to the structure module. -/
theorem hBranchNormalization_exceptionalSheetConormalModules
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    let A := rayBoundary K 0
    let a := rayBoundaryInclusion K 0
    let I := closedSubschemeIdealModule (rayBoundaryIdeal K 0)
    ∃ s : ULift.{u} CoverCharacter → (A ⟶ Z),
      (∀ g, IsClosedImmersion (s g)) ∧
      (∀ g, s g ≫ p = a) ∧
      (∀ g, Nonempty ((Scheme.Modules.pullback (s g)).obj (closedSubschemeIdealModule (s g).ker) ≅
        (Scheme.Modules.pullback a).obj I)) ∧
      ∀ g h, g ≠ h →
        Nonempty ((Scheme.Modules.pullback (s g)).obj (closedSubschemeIdealModule (s h).ker) ≅
          structureModule A) := by
  let p := toricKummerCoverMap K (hBranchRatio K)
  let a := rayBoundaryInclusion K 0
  let I := rayBoundaryIdeal K 0
  let M := closedSubschemeIdealModule I
  let J := I.comap p
  obtain ⟨s, hs, hp, hd, hLocal⟩ := hBranchNormalization_exceptionalSheetRestrictionWithDisjointness K hζ hω
  obtain ⟨e⟩ := hBranchNormalization_boundaryIdealPullback K 0 hω
  refine ⟨s, hs, hp, ?_, ?_⟩
  · intro g
    obtain ⟨U, hU, hEq⟩ := hLocal g
    let d := pullbackClosedSubschemeIdealIsoOfOpenEquality (s g) (s g).ker J U hU hEq
    exact ⟨d ≪≫ (Scheme.Modules.pullback (s g)).mapIso e ≪≫
      (pullbackFactorization (s g) p a (hp g) M).symm⟩
  · intro g h hgh
    letI : IsClosedImmersion (s h) := hs h
    have hOff : (s h).ker.comap (s g) = ⊤ :=
      closedImmersion_ker_comap_eq_top_of_disjoint (s g) (s h) (hd hgh)
    exact ⟨pullbackClosedSubschemeIdealIsoUnit (s g) (s h).ker hOff⟩

end

end Uniruledness.AbelianCover
