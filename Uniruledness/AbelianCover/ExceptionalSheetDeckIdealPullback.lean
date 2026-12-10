import Uniruledness.AbelianCover.ClosedSubschemeIdealIsomorphismPullback
import Uniruledness.AbelianCover.ExceptionalSheetDeckPermutation

/-!
# Deck pullback permutes the actual exceptional ideal modules
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalDeckIdealIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling back the ideal module of the image exceptional sheet
gives the ideal module of its original sheet. -/
def hBranchExceptionalSheetDeckIdealPullback {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3)
    (g : CoverCharacter) (i : ULift.{u} CoverCharacter) :
    let S := hBranchExceptionalSheetEquiv K hξ hω
    let j := hBranchExceptionalSheetDeckPerm K hξ hω g i
    let d := hBranchCoverDeckIso K hω g
    (Scheme.Modules.pullback d.hom).obj (closedSubschemeIdealModule (S j).val.ker) ≅
      closedSubschemeIdealModule (S i).val.ker := by
  let S := hBranchExceptionalSheetEquiv K hξ hω
  let j := hBranchExceptionalSheetDeckPerm K hξ hω g i
  let d := hBranchCoverDeckIso K hω g
  letI : IsClosedImmersion (S j).val := hBranchExceptionalSheetEquiv_isClosedImmersion K hξ hω j
  have h : (S j).val ≫ d.inv = (S i).val := by
    rw [show (S j).val = (S i).val ≫ d.hom from hBranchExceptionalSheetDeckPerm_apply K hξ hω g i,
      Category.assoc, d.hom_inv_id, Category.comp_id]
  have hKer : ((S j).val ≫ d.inv).ker = (S i).val.ker := congrArg Scheme.Hom.ker h
  let E : closedSubschemeIdealModule ((S j).val ≫ d.inv).ker ≅ closedSubschemeIdealModule (S i).val.ker :=
    eqToIso (congrArg closedSubschemeIdealModule hKer)
  exact closedSubschemeIdealModulePullbackIso d (S j).val ≪≫ E

end

end Uniruledness.AbelianCover
