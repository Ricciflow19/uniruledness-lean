import Uniruledness.AbelianCover.ToricUntwistedCotangentCechHOne

/-!
# The sum of the toric cotangent Čech dimensions for the cover characters
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

variable (K : Type*) [Field K]

/-- The regular toric cotangent frame contribution with the twist of a
cover character. -/
abbrev ToricCharacterCotangentCechHOne (a : CoverCharacter) :=
  ToricCotangentFrameCechHOne K (characterDegree a : ℤ) (Int.ofNat_nonneg _)

theorem toricCharacterCotangentCechHOne_finrank (a : CoverCharacter) :
    Module.finrank K (ToricCharacterCotangentCechHOne K a) = if a = 0 then 3 else 1 := by
  by_cases ha : a = 0
  · subst a
    let H (n : ℕ) := Module.finrank K (ToricCotangentFrameCechHOne K (n : ℤ) (Int.ofNat_nonneg n))
    have h : characterDegree (0 : CoverCharacter) = 0 := by decide
    change H (characterDegree 0) = if (0 : CoverCharacter) = 0 then 3 else 1
    rw [congrArg H h, if_pos rfl]
    exact toricUntwistedCotangentFrameCechHOne_finrank K
  · rw [if_neg ha]
    have hk : 0 < (characterDegree a : ℤ) := by
      rcases characterDegree_eq_one_or_two a ha with h | h <;> rw [h] <;> decide
    exact negativeHToricCotangentFrameCechHOne_finrank K (characterDegree a : ℤ) hk

/-- The 27 toric frame contributions have total dimension 29: three from
the trivial character and one from each of the other characters. -/
theorem toricCharacterCotangentCechHOne_total_finrank :
    Module.finrank K (∀ a : CoverCharacter, ToricCharacterCotangentCechHOne K a) = 29 := by
  letI (a : CoverCharacter) : Module.Finite K (ToricCharacterCotangentCechHOne K a) := by
    apply Module.finite_of_finrank_pos
    rw [toricCharacterCotangentCechHOne_finrank]
    split <;> decide
  rw [Module.finrank_pi_fintype]
  simp_rw [toricCharacterCotangentCechHOne_finrank]
  have hCard : Fintype.card CoverCharacter = 27 := coverCharacter_card
  calc
    _ = ∑ a : CoverCharacter, ((if a = 0 then (2 : ℕ) else 0) + 1) := by
      apply Finset.sum_congr rfl
      intro a _
      split <;> simp_all
    _ = 29 := by simp [Finset.sum_add_distrib, hCard]

end Uniruledness.AbelianCover
