import Uniruledness.AbelianCover.ExplicitBranchCharacterTransitions
import Uniruledness.AbelianCover.ToricCechExactnessInFrames
import Uniruledness.AbelianCover.ToricTrivialCech

/-!
# Degree-one Čech exactness for every branch character
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable (K : Type*) [Field K]

/-- Degree-one exactness for the trivial Cartier frame on the toric cover. -/
theorem toricTrivialCechFrames_exact_one (c : ToricCechCochainOne K)
    (hc : ∀ x y z, toricCechDifferentialOne K (liftCoordinates ⟨0, 0, 0⟩) c x y z = 0) :
    ∃ a : ToricCechCochainZero K, ∀ x y,
      toricCechDifferentialZero K (liftCoordinates ⟨0, 0, 0⟩) a x y = c x y :=
  toricCech_exact_one_of_Laurent K _ (toricTrivialLaurentCechOne_exact K) c hc

/-- Every character component of the branch Čech complex is exact in degree one. -/
theorem branchCharacterCechFrames_exact_one (a : CoverCharacter) (c : ToricCechCochainOne K)
    (hc : ∀ x y z, toricCechDifferentialOne K (branchCharacterDivisor a) c x y z = 0) :
    ∃ b : ToricCechCochainZero K, ∀ x y,
      toricCechDifferentialZero K (branchCharacterDivisor a) b x y = c x y := by
  rw [branchCharacterDivisor_eq_lift] at hc ⊢
  by_cases ha : a = 0
  · subst a
    have hZero : characterDegree 0 = 0 := by decide
    simp only [hZero, Nat.cast_zero, neg_zero] at hc ⊢
    exact toricTrivialCechFrames_exact_one K c hc
  · have hk : 0 < (characterDegree a : ℤ) := by
      rcases characterDegree_eq_one_or_two a ha with h | h <;> rw [h] <;> decide
    exact negativeHCechFrames_exact_one K _ hk c hc

/-- All 27 character primitives can be chosen simultaneously. -/
theorem branchCharacterCechFrames_exact_one_family (c : CoverCharacter → ToricCechCochainOne K)
    (hc : ∀ a x y z, toricCechDifferentialOne K (branchCharacterDivisor a) (c a) x y z = 0) :
    ∃ b : CoverCharacter → ToricCechCochainZero K, ∀ a x y,
      toricCechDifferentialZero K (branchCharacterDivisor a) (b a) x y = c a x y := by
  classical
  choose b hb using fun a => branchCharacterCechFrames_exact_one K a (c a) (hc a)
  exact ⟨b, hb⟩

end Uniruledness.AbelianCover
