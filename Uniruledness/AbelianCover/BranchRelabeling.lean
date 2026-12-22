import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Uniruledness.AbelianCover.BranchData

/-!
# Relabeling the four branches

The character residues are precisely the four-tuples summing to zero.
This permits changing the denominator to any branch with a unit section.
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

private def residueSum : (Fin 4 → ZMod 3) →+ ZMod 3 where
  toFun r := ∑ i, r i
  map_zero' := by simp
  map_add' r s := by simp [Pi.add_apply, Finset.sum_add_distrib]

abbrev ZeroSumResidues := residueSum.ker

theorem branchValue_castSucc (a : CoverCharacter) (i : Fin 3) :
    branchValue a i.castSucc = a i := by
  unfold branchValue
  rw [inertiaLabel_table]
  fin_cases i <;> simp [Fin.sum_univ_three, Fin.castSucc, Fin.castLE]

theorem branchValue_last (a : CoverCharacter) : branchValue a 3 = -(∑ i, a i) := by
  rw [branchValue, inertiaLabel_table]
  simp [Fin.sum_univ_three] <;> ring

private theorem branchValue_sum_zero (a : CoverCharacter) : ∑ i, branchValue a i = 0 := by
  rw [Fin.sum_univ_castSucc, show Fin.last 3 = (3 : Fin 4) by decide]
  simp [branchValue_castSucc, branchValue_last]

/-- Characters identify with four residue coordinates with sum zero. -/
def characterResidueEquiv : CoverCharacter ≃+ ZeroSumResidues where
  toFun a := ⟨branchValue a, branchValue_sum_zero a⟩
  invFun r i := r.val i.castSucc
  left_inv a := funext (branchValue_castSucc a)
  right_inv r := by
    apply Subtype.ext
    funext i
    change branchValue (fun j => r.val j.castSucc) i = r.val i
    refine Fin.lastCases ?_ (fun j => branchValue_castSucc _ j) i
    have h : (∑ i, r.val i) = 0 := r.property
    rw [Fin.sum_univ_castSucc, show Fin.last 3 = (3 : Fin 4) by decide] at h
    rw [show Fin.last 3 = (3 : Fin 4) by decide, branchValue_last]
    linear_combination -h
  map_add' a b := by
    apply Subtype.ext
    funext i
    change branchValue (a + b) i = branchValue a i + branchValue b i
    simp [branchValue, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem permuteResidueSum (π : Equiv.Perm (Fin 4)) (r : ZeroSumResidues) :
    (∑ i, r.val (π i)) = 0 :=
  (Fintype.sum_equiv π (fun i => r.val (π i)) r.val (fun _ => rfl)).trans r.property

private def permuteResidues (π : Equiv.Perm (Fin 4)) : ZeroSumResidues ≃+ ZeroSumResidues where
  toFun r := ⟨fun i => r.val (π i), permuteResidueSum π r⟩
  invFun r := ⟨fun i => r.val (π.symm i), permuteResidueSum π.symm r⟩
  left_inv r := by
    apply Subtype.ext
    funext i
    change r.val (π (π.symm i)) = r.val i
    rw [Equiv.apply_symm_apply]
  right_inv r := by
    apply Subtype.ext
    funext i
    change r.val (π.symm (π i)) = r.val i
    rw [Equiv.symm_apply_apply]
  map_add' _ _ := rfl

/-- A permutation of the four branches acts by reindexing the zero-sum residues. -/
def branchCharacterRelabel (π : Equiv.Perm (Fin 4)) : CoverCharacter ≃+ CoverCharacter :=
  (characterResidueEquiv.trans (permuteResidues π)).trans characterResidueEquiv.symm

theorem branchValue_relabel (π : Equiv.Perm (Fin 4)) (a : CoverCharacter) (i : Fin 4) :
    branchValue (branchCharacterRelabel π a) i = branchValue a (π i) :=
  congrArg (fun r : ZeroSumResidues => r.val i)
    (characterResidueEquiv.apply_symm_apply (permuteResidues π (characterResidueEquiv a)))

theorem branchCarry_relabel (π : Equiv.Perm (Fin 4)) (a b : CoverCharacter) (i : Fin 4) :
    branchCarry (branchCharacterRelabel π a) (branchCharacterRelabel π b) i =
      branchCarry a b (π i) := by
  simp [branchCarry, branchResidue, branchValue_relabel]

theorem characterDegree_relabel (π : Equiv.Perm (Fin 4)) (a : CoverCharacter) :
    characterDegree (branchCharacterRelabel π a) = characterDegree a := by
  unfold characterDegree
  apply congrArg (fun n : ℕ => n / 3)
  exact Fintype.sum_equiv π _ _ (fun i => by simp [branchResidue, branchValue_relabel])

end Uniruledness.AbelianCover
