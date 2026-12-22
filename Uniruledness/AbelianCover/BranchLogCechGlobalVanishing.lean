import Uniruledness.AbelianCover.ExplicitBranchCharacterLogCechHOne

/-!
# Vanishing of global differentials in the explicit character complexes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K]

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A regular toric differential of any nonpositive twist by the
hyperplane class vanishes if it is compatible on the chart overlaps. -/
theorem toricRegularCotangentCechZero_eq_zero (k : ℤ) (hk : 0 ≤ k)
    (x : ToricCotangentCechZero K)
    (hx : toricRegularCotangentCechDZero K (liftCoordinates ⟨0, 0, -k⟩) x = 0) : x = 0 := by
  let v := toricRegularCotangentFrameZero K x
  have hv : toricLogCechDZero K (liftCoordinates ⟨0, 0, -k⟩) v = 0 := by
    rw [← toricRegularCotangentFrame_comm_zero, hx, map_zero]
  suffices h : v = 0 by
    exact toricRegularCotangentFrameZero_injective K (h.trans (map_zero _).symm)
  rcases hk.eq_or_lt with h | h
  · subst k
    let y : (toricLogCechDZero K (liftCoordinates ⟨0, 0, -(0 : ℤ)⟩)).ker := ⟨v, hv⟩
    have hr : toricLogResidueCechRZero K v = 0 :=
      (toricRegularCotangentFrame_exact_zero K v).mpr ⟨x, rfl⟩
    have hy : toricCechGlobalLogResidues K 0 y = 0 := by
      apply Subtype.ext
      exact hr
    exact congrArg Subtype.val
      (toricCechGlobalLogResidues_zero_injective K (hy.trans (map_zero _).symm))
  · funext r
    exact negativeHCechZero_cocycle_eq_zero K k h (v r) (congrFun hv r)

variable [CharZero K]

local instance globalVanishingBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem branchLogCechZero_eq_zero (U : Finset (Fin 4)) (k : ℤ) (hk : 0 ≤ k)
    (negativeOrEmpty : 0 < k ∨ U = ∅) (x : BranchLogCechZero K U)
    (hx : branchLogCechDZero K U (liftCoordinates ⟨0, 0, -k⟩) x = 0) : x = 0 := by
  let d := liftCoordinates ⟨0, 0, -k⟩
  have hr : branchLogCechResidueZero K U x = 0 := by
    rcases negativeOrEmpty with h | h
    · apply hBranchNegativeResidueCechDZero_injective K U k h
      rw [← branchLogCechResidue_comm_zero, hx, map_zero, map_zero]
    · subst U
      funext b
      exact (Finset.notMem_empty b.val b.property).elim
  obtain ⟨y, rfl⟩ := (branchLogCechResidue_exact_zero K U x).mp hr
  have hy : toricRegularCotangentCechDZero K d y = 0 := by
    apply branchLogCechRegularOne_injective K U
    rw [branchLogCechRegular_comm_zero, hx, map_zero]
  rw [toricRegularCotangentCechZero_eq_zero K k hk y hy, map_zero]

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- All 27 character complexes of the cover have zero degree-zero cohomology. -/
theorem branchCharacterLogCechZero_eq_zero (a : CoverCharacter)
    (x : BranchLogCechZero K (branchCharacterLogSupport a))
    (hx : branchLogCechDZero K (branchCharacterLogSupport a) (branchCharacterDivisor a) x = 0) :
    x = 0 := by
  rw [branchCharacterDivisor_eq_lift] at hx
  apply branchLogCechZero_eq_zero K _ (characterDegree a) (Int.natCast_nonneg _) _ x hx
  by_cases ha : a = 0
  · right
    simpa only [ha] using branchCharacterLogSupport_zero
  · left
    rcases characterDegree_eq_one_or_two a ha with h | h <;> rw [h] <;> decide

end

end Uniruledness.AbelianCover
