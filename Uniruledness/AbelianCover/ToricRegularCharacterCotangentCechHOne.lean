import Uniruledness.AbelianCover.ToricCharacterCotangentCechHOne
import Uniruledness.AbelianCover.ToricRegularCotangentCechHOne

/-!
# First Čech cohomology of the ordinary toric differentials in every character twist
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable (K : Type*) [Field K]

/-- For each character, compare its ordinary toric differential cochains
with the residue-kernel model of the same Cartier twist. -/
def toricRegularCharacterCotangentCechHOneEquiv (a : CoverCharacter) :
    ToricRegularCotangentCechHOne K (branchCharacterDivisor a) ≃ₗ[K]
      ToricCharacterCotangentCechHOne K a := by
  rw [branchCharacterDivisor_eq_lift]
  exact toricRegularCotangentCechHOneEquiv K (characterDegree a : ℤ) (Int.ofNat_nonneg _)

theorem toricRegularCharacterCotangentCechHOne_finrank (a : CoverCharacter) :
    Module.finrank K (ToricRegularCotangentCechHOne K (branchCharacterDivisor a)) =
      if a = 0 then 3 else 1 :=
  (toricRegularCharacterCotangentCechHOneEquiv K a).finrank_eq.trans
    (toricCharacterCotangentCechHOne_finrank K a)

theorem toricRegularCharacterCotangentCechHOne_total_finrank :
    Module.finrank K (∀ a : CoverCharacter, ToricRegularCotangentCechHOne K (branchCharacterDivisor a)) = 29 :=
  (LinearEquiv.piCongrRight (toricRegularCharacterCotangentCechHOneEquiv K)).finrank_eq.trans
    (toricCharacterCotangentCechHOne_total_finrank K)

end

end Uniruledness.AbelianCover
