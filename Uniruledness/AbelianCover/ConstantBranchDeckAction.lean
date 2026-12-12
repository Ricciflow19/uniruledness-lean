import Uniruledness.AbelianCover.ConstantBranchSections
import Uniruledness.AbelianCover.SplitBranchDeckAction

/-!
# Deck translation in the splitting by nonzero constant sections
-/

namespace Uniruledness.AbelianCover

universe u

noncomputable section

variable {K R : Type u} [Field K] [IsAlgClosed K] [CommRing R] [IsNoetherianRing R] [Algebra K R]

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The splitting by nonzero constant branch sections intertwines
the deck action with translation of the sheet labels. -/
theorem constantBranchAlgebraEquiv_characterAction (s : Fin 4 → K) (hs : ∀ i, s i ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (g b : CoverCharacter)
    (x : BranchAlgebra (algebraMap K R ∘ s)) :
    constantBranchAlgebraEquiv s hs hζ
        (branchAlgebraCharacterAction (algebraMap K R ∘ s) hζ g x) b =
      constantBranchAlgebraEquiv s hs hζ x (b + g) := by
  have hPower (j j' : ZMod 3) : ζ ^ (j + j').val = ζ ^ j.val * ζ ^ j'.val := by
    rw [ZMod.val_add, ← pow_add]
    exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hζ.pow_eq_one
  have hShift (a : K) (j j' : ZMod 3) :
      algebraMap K R (a * ζ ^ (j + j').val) =
        algebraMap K R (ζ ^ j'.val) * algebraMap K R (a * ζ ^ j.val) := by
    rw [hPower, ← map_mul]
    exact congrArg (algebraMap K R) (by ring)
  unfold constantBranchAlgebraEquiv
  apply splitBranchAlgebraEquiv_characterAction
  intro i j j'
  exact hShift _ j j'

end

end Uniruledness.AbelianCover
