import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Uniruledness.AbelianCover.BranchScrollCoefficients

/-!
# Simple triple roots in both parameter charts
-/

namespace Uniruledness.AbelianCover

variable {K : Type*} [Field K] [CharZero K]

def branchScrollForwardVelocity (t : K) : Fin 4 → K × K :=
  ![⟨0, 0⟩, ⟨2 * t, 1⟩, ⟨0, 1⟩, ⟨2 * t, 2⟩]

def branchScrollReverseVelocity (v : K) : Fin 4 → K × K :=
  ![⟨0, 0⟩, ⟨2 * v, 0⟩, ⟨2 * v, 1⟩, ⟨4 * v, 3⟩]

def branchScrollMinorRate (a da : Fin 4 → K × K) (i j l : Fin 4) : K :=
  ((da j).1 - (da i).1) * ((a l).2 - (a i).2) +
    ((a j).1 - (a i).1) * ((da l).2 - (da i).2) -
    ((da l).1 - (da i).1) * ((a j).2 - (a i).2) -
    ((a l).1 - (a i).1) * ((da j).2 - (da i).2)

theorem branchScrollForward_ordinaryTriple (t : K) (i j l : Fin 4)
    (hij : i < j) (hjl : j < l) (h : branchScrollMinor (branchScrollForward t) i j l = 0) :
    branchScrollMinorRate (branchScrollForward t) (branchScrollForwardVelocity t) i j l ≠ 0 := by
  obtain ⟨m₁, m₂, m₃, m₄⟩ := branchScrollForward_minors t
  obtain ⟨s₁, s₂, s₃, s₄⟩ := branchScrollForward_simpleZeros t
  fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num at hij <;> norm_num at hjl
  · exact fun hn => s₁ (m₁.symm.trans h) (by
      simp [branchScrollMinorRate, branchScrollForward, branchScrollForwardVelocity] at hn
      linear_combination hn)
  · exact fun hn => s₂ (m₂.symm.trans h) (by
      simp [branchScrollMinorRate, branchScrollForward, branchScrollForwardVelocity] at hn
      linear_combination hn)
  · exact fun hn => s₃ (neg_eq_zero.mp (m₃.symm.trans h)) (by
      simp [branchScrollMinorRate, branchScrollForward, branchScrollForwardVelocity] at hn
      linear_combination -hn)
  · exact fun hn => s₄ (neg_eq_zero.mp (m₄.symm.trans h)) (by
      simp [branchScrollMinorRate, branchScrollForward, branchScrollForwardVelocity] at hn
      linear_combination -hn)

theorem branchScrollReverse_minors (t : K) :
    branchScrollMinor (branchScrollReverse t) 0 1 2 = t ^ 3 + t + 1 ∧
    branchScrollMinor (branchScrollReverse t) 0 1 3 = 3 * t ^ 3 + 3 * t + 1 ∧
    branchScrollMinor (branchScrollReverse t) 0 2 3 = -(-t ^ 3 + t + 1) ∧
    branchScrollMinor (branchScrollReverse t) 1 2 3 = -(t ^ 3 + 3 * t + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [branchScrollMinor, branchScrollReverse] <;> ring

private theorem branchScrollReverseCubic_simple (t a b : K) (hDisc : 27 * a + 4 * b ^ 3 ≠ 0)
    (h : a * t ^ 3 + b * t + 1 = 0) : 3 * a * t ^ 2 + b ≠ 0 := by
  intro hcrit
  have hz : 2 * b * t + 3 = 0 := by linear_combination 3 * h - t * hcrit
  apply hDisc
  linear_combination 4 * b ^ 2 * hcrit - 3 * a * (2 * b * t - 3) * hz

theorem branchScrollReverse_ordinaryTriple (t : K) (i j l : Fin 4)
    (hij : i < j) (hjl : j < l) (h : branchScrollMinor (branchScrollReverse t) i j l = 0) :
    branchScrollMinorRate (branchScrollReverse t) (branchScrollReverseVelocity t) i j l ≠ 0 := by
  obtain ⟨m₁, m₂, m₃, m₄⟩ := branchScrollReverse_minors t
  fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num at hij <;> norm_num at hjl
  · exact fun hn => branchScrollReverseCubic_simple t 1 1 (by norm_num)
      (by simpa using m₁.symm.trans h) (by
      simp [branchScrollMinorRate, branchScrollReverse, branchScrollReverseVelocity] at hn
      linear_combination hn)
  · exact fun hn => branchScrollReverseCubic_simple t 3 3 (by norm_num)
      (m₂.symm.trans h) (by
      simp [branchScrollMinorRate, branchScrollReverse, branchScrollReverseVelocity] at hn
      linear_combination hn)
  · exact fun hn => branchScrollReverseCubic_simple t (-1) 1 (by norm_num)
      (by simpa using neg_eq_zero.mp (m₃.symm.trans h)) (by
      simp [branchScrollMinorRate, branchScrollReverse, branchScrollReverseVelocity] at hn
      linear_combination -hn)
  · exact fun hn => branchScrollReverseCubic_simple t 1 3 (by norm_num)
      (by simpa using neg_eq_zero.mp (m₄.symm.trans h)) (by
      simp [branchScrollMinorRate, branchScrollReverse, branchScrollReverseVelocity] at hn
      linear_combination -hn)

theorem branchScrollReverse_no_fourfold (t : K)
    (hp : branchScrollMinor (branchScrollReverse t) 0 1 2 = 0)
    (hq : branchScrollMinor (branchScrollReverse t) 0 1 3 = 0) : False := by
  obtain ⟨h₁, h₂, _, _⟩ := branchScrollReverse_minors t
  rw [h₁] at hp
  rw [h₂] at hq
  have h : (2 : K) = 0 := by linear_combination 3 * hp - hq
  norm_num at h

end Uniruledness.AbelianCover
