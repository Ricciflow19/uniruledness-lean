import Uniruledness.AbelianCover.BranchGenericCotangentDeckAction
import Uniruledness.AbelianCover.BranchRationalCotangentLocalization

/-!
# Compatibility of deck action with restriction of the branch equations
-/

namespace Uniruledness.AbelianCover

universe u

noncomputable section

open scoped BigOperators

variable {K A B : Type u} [Field K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting the branch equations over the ground field commutes
with the deck action on character coordinates. -/
theorem branchAlgebraBaseChange_characterAction (s : Fin 4 → A)
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (g : CoverCharacter) :
    let q := branchAlgebraBaseChangeAlgHom (K := K) (B := B) s
    q.comp ((branchAlgebraCharacterAction s hξ g).restrictScalars K) =
      ((branchAlgebraCharacterAction (algebraMap A B ∘ s) hξ g).restrictScalars K).comp q := by
  apply branchAlgebraAlgHom_ext_basis s
  intro a r
  change branchAlgebraMap (algebraMap A B) s (branchAlgebraCharacterAction s hξ g (branchBasis s a r)) =
    branchAlgebraCharacterAction (algebraMap A B ∘ s) hξ g
      (branchAlgebraMap (algebraMap A B) s (branchBasis s a r))
  rw [branchAlgebraCharacterAction_basis, branchAlgebraMap_basis, branchAlgebraMap_basis,
    branchAlgebraCharacterAction_basis, map_mul, ← IsScalarTower.algebraMap_apply K A B]

end

end Uniruledness.AbelianCover
