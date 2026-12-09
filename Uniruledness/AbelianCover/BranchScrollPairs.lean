import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Uniruledness.AbelianCover.BranchScrollCoefficients

/-!
# Distinct coefficient rows for the four explicit branches
-/

namespace Uniruledness.AbelianCover

variable {K : Type*} [Field K] [CharZero K]

private theorem branchScrollForward_ne (t : K) (i j : Fin 4) (hij : i < j) :
    branchScrollForward t i ≠ branchScrollForward t j := by
  fin_cases i <;> fin_cases j <;> norm_num at hij
  · intro h
    have ht := congrArg Prod.snd h
    change 0 = t at ht
    have hf := congrArg Prod.fst h
    change 0 = t ^ 2 + 1 at hf
    norm_num [← ht] at hf
  · intro h
    have hf := congrArg Prod.fst h
    change (0 : K) = 1 at hf
    exact zero_ne_one hf
  · intro h
    have hf := congrArg Prod.fst h
    have hg := congrArg Prod.snd h
    change 0 = t ^ 2 + 2 at hf
    change 0 = 2 * t + 3 at hg
    have hz : (17 : K) = 0 := by linear_combination -4 * hf + (2 * t - 3) * hg
    norm_num at hz
  · intro h
    have hg := congrArg Prod.snd h
    change t = t + 1 at hg
    have hz : (1 : K) = 0 := by linear_combination -hg
    exact one_ne_zero hz
  · intro h
    have hf := congrArg Prod.fst h
    change t ^ 2 + 1 = t ^ 2 + 2 at hf
    have hz : (1 : K) = 0 := by linear_combination -hf
    exact one_ne_zero hz
  · intro h
    have hf := congrArg Prod.fst h
    have hg := congrArg Prod.snd h
    change 1 = t ^ 2 + 2 at hf
    change t + 1 = 2 * t + 3 at hg
    have ht : t = -2 := by linear_combination -hg
    norm_num [ht] at hf

theorem branchScrollForward_injective (t : K) : Function.Injective (branchScrollForward t) := by
  intro i j h
  by_contra hn
  rcases lt_or_gt_of_ne hn with hij | hji
  · exact branchScrollForward_ne t i j hij h
  · exact branchScrollForward_ne t j i hji h.symm

theorem branchScrollReverse_on_overlap (v : K) (hv : v ≠ 0) (i : Fin 4) :
    branchScrollReverse v i =
      (v ^ 2 * (branchScrollForward v⁻¹ i).1, v * (branchScrollForward v⁻¹ i).2) := by
  fin_cases i <;> apply Prod.ext <;>
    simp [branchScrollReverse, branchScrollForward] <;> field_simp <;> ring

theorem branchScrollReverse_injective (v : K) : Function.Injective (branchScrollReverse v) := by
  intro i j h
  by_cases hv : v = 0
  · subst v
    fin_cases i <;> fin_cases j <;> norm_num [branchScrollReverse] at h <;> decide
  · apply branchScrollForward_injective v⁻¹
    rw [branchScrollReverse_on_overlap v hv i, branchScrollReverse_on_overlap v hv j] at h
    apply Prod.ext
    · exact mul_left_cancel₀ (pow_ne_zero _ hv) (congrArg Prod.fst h)
    · exact mul_left_cancel₀ hv (congrArg Prod.snd h)

end Uniruledness.AbelianCover
