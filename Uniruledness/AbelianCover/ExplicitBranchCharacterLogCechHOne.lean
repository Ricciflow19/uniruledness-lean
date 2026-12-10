import Uniruledness.AbelianCover.ExplicitBranchLogCechHOne
import Uniruledness.AbelianCover.ToricRegularCharacterCotangentCechHOne

/-!
# The first Čech cohomology of the 27 explicit logarithmic character twists
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

universe u

noncomputable section

/-- Exactly the branches where the character has a nonzero inertia residue. -/
def branchCharacterLogSupport (a : CoverCharacter) : Finset (Fin 4) :=
  Finset.univ.filter fun b => branchResidue a b ≠ 0

@[simp]
theorem branchCharacterLogSupport_zero : branchCharacterLogSupport 0 = ∅ := by
  simp [branchCharacterLogSupport, branchResidue, branchValue]

variable (K : Type u) [Field K] [CharZero K]

local instance characterLogHOneIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 6800000 in
set_option backward.isDefEq.respectTransparency false in
/-- With no logarithmic branches, the ordinary-to-logarithmic map
induces an isomorphism for every Cartier twist. -/
def emptyBranchLogCechHOneEquiv (d : InvariantDivisor) :
    ToricRegularCotangentCechHOne K d ≃ₗ[K] BranchLogCechHOne K ∅ d := by
  let U : Finset (Fin 4) := ∅
  letI : IsEmpty (U : Type) := ⟨fun b => Finset.notMem_empty b.val b.property⟩
  let s (b : U) : ToricSection K (boundaryDivisor 5) := hBranchSection K b.val
  let d₀ := toricSectionQuotientCechFamilyDZero K d s
  let d₁ := toricSectionQuotientCechFamilyDOne K d s
  have h₀ : Function.Injective d₀ := fun x y _ => funext fun b => isEmptyElim b
  have h₁ : Function.Exact d₀ d₁ := by
    intro x
    constructor
    · intro _
      exact ⟨0, funext fun b => isEmptyElim b⟩
    · intro _
      exact funext fun b => isEmptyElim b
  exact cechHOneEquivOfExactResidues
    (toricRegularCotangentCechDZero K d) (toricRegularCotangentCechDOne K d)
    (branchLogCechDZero K U d) (branchLogCechDOne K U d) d₀ d₁
    (branchLogCechRegularZero K U) (branchLogCechRegularOne K U) (branchLogCechRegularTwo K U)
    (branchLogCechResidueZero K U) (branchLogCechResidueOne K U) (branchLogCechResidueTwo K U)
    (toricRegularCotangentCechDOne_comp_zero K d) (branchLogCechDOne_comp_zero K U d)
    (branchLogCechRegular_comm_zero K U d) (branchLogCechRegular_comm_one K U d)
    (branchLogCechResidue_comm_zero K U d) (branchLogCechResidue_comm_one K U d)
    (branchLogCechRegularOne_injective K U) (branchLogCechRegularTwo_injective K U)
    (branchLogCechResidue_exact_zero K U) (branchLogCechResidue_exact_one K U)
    (branchLogCechResidueZero_surjective K U) h₀ h₁

/-- Each character's actual logarithmic Čech group agrees with its
ordinary toric cotangent group in the prescribed twist. -/
def branchCharacterLogCechHOneEquiv (a : CoverCharacter) :
    ToricRegularCotangentCechHOne K (branchCharacterDivisor a) ≃ₗ[K]
      BranchLogCechHOne K (branchCharacterLogSupport a) (branchCharacterDivisor a) := by
  by_cases ha : a = 0
  · subst a
    rw [branchCharacterLogSupport_zero]
    exact emptyBranchLogCechHOneEquiv K (branchCharacterDivisor 0)
  · rw [branchCharacterDivisor_eq_lift]
    have hk : 0 < (characterDegree a : ℤ) := by
      rcases characterDegree_eq_one_or_two a ha with h | h <;> rw [h] <;> decide
    exact hBranchNegativeLogCechHOneEquiv K (branchCharacterLogSupport a) (characterDegree a) hk

theorem branchCharacterLogCechHOne_finrank (a : CoverCharacter) :
    Module.finrank K (BranchLogCechHOne K (branchCharacterLogSupport a) (branchCharacterDivisor a)) =
      if a = 0 then 3 else 1 :=
  (branchCharacterLogCechHOneEquiv K a).finrank_eq.symm.trans
    (toricRegularCharacterCotangentCechHOne_finrank K a)

/-- The full product of the explicit logarithmic character Čech groups
has dimension 29, with contributions three and twenty-six. -/
theorem branchCharacterLogCechHOne_total_finrank :
    Module.finrank K (∀ a : CoverCharacter,
      BranchLogCechHOne K (branchCharacterLogSupport a) (branchCharacterDivisor a)) = 29 :=
  (LinearEquiv.piCongrRight (branchCharacterLogCechHOneEquiv K)).finrank_eq.symm.trans
    (toricRegularCharacterCotangentCechHOne_total_finrank K)

end

end Uniruledness.AbelianCover
