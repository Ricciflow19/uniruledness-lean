import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coefficients of four explicit branch sections

The six monomials of the toric linear system have the form
`u, x, xt, xt², y, yt` on one chart of the parameter line. Each section
has coefficient one on `u`. The other two coefficients are polynomials
of degrees at most two and one respectively.
-/

namespace Uniruledness.AbelianCover

open Matrix

section Ring

variable {K : Type*} [CommRing K]

def branchScrollForward (t : K) : Fin 4 → K × K :=
  ![⟨0, 0⟩, ⟨t ^ 2 + 1, t⟩, ⟨1, t + 1⟩, ⟨t ^ 2 + 2, 2 * t + 3⟩]

def branchScrollReverse (v : K) : Fin 4 → K × K :=
  ![⟨0, 0⟩, ⟨1 + v ^ 2, 1⟩, ⟨v ^ 2, 1 + v⟩, ⟨1 + 2 * v ^ 2, 2 + 3 * v⟩]

def branchScrollMinor (a : Fin 4 → K × K) (i j l : Fin 4) : K :=
  ((a j).1 - (a i).1) * ((a l).2 - (a i).2) -
    ((a l).1 - (a i).1) * ((a j).2 - (a i).2)

theorem branchScrollForward_minors (t : K) :
    branchScrollMinor (branchScrollForward t) 0 1 2 = t ^ 3 + t ^ 2 + 1 ∧
    branchScrollMinor (branchScrollForward t) 0 1 3 = t ^ 3 + 3 * t ^ 2 + 3 ∧
    branchScrollMinor (branchScrollForward t) 0 2 3 = -(t ^ 3 + t ^ 2 - 1) ∧
    branchScrollMinor (branchScrollForward t) 1 2 3 = -(t ^ 3 + 3 * t ^ 2 + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [branchScrollMinor, branchScrollForward] <;> ring

theorem branchScrollReverse_minors_at_zero :
    branchScrollMinor (branchScrollReverse (0 : K)) 0 1 2 = 1 ∧
    branchScrollMinor (branchScrollReverse (0 : K)) 0 1 3 = 1 ∧
    branchScrollMinor (branchScrollReverse (0 : K)) 0 2 3 = -1 ∧
    branchScrollMinor (branchScrollReverse (0 : K)) 1 2 3 = -1 := by
  norm_num [branchScrollMinor, branchScrollReverse]

end Ring

variable {K : Type*} [Field K] [CharZero K]

private theorem branchScrollCubic_simple (t a b : K) (hb : b ≠ 0)
    (hDisc : 27 * b + 4 * a ^ 3 ≠ 0) (h : t ^ 3 + a * t ^ 2 + b = 0) :
    3 * t ^ 2 + 2 * a * t ≠ 0 := by
  intro hz
  have hm : t * (3 * t + 2 * a) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp hm with ht | hcrit
  · exact hb (by simpa [ht] using h)
  · apply hDisc
    linear_combination 27 * h - (9 * t ^ 2 + 3 * a * t - 2 * a ^ 2) * hcrit

theorem branchScrollForward_simpleZeros (t : K) :
    (t ^ 3 + t ^ 2 + 1 = 0 → 3 * t ^ 2 + 2 * t ≠ 0) ∧
    (t ^ 3 + 3 * t ^ 2 + 3 = 0 → 3 * t ^ 2 + 6 * t ≠ 0) ∧
    (t ^ 3 + t ^ 2 - 1 = 0 → 3 * t ^ 2 + 2 * t ≠ 0) ∧
    (t ^ 3 + 3 * t ^ 2 + 1 = 0 → 3 * t ^ 2 + 6 * t ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using branchScrollCubic_simple t 1 1 (by norm_num) (by norm_num)
  · have h := branchScrollCubic_simple t 3 3 (by norm_num) (by norm_num)
    norm_num at h
    exact h
  · simpa [sub_eq_add_neg] using branchScrollCubic_simple t 1 (-1) (by norm_num) (by norm_num)
  · have h := branchScrollCubic_simple t 3 1 (by norm_num) (by norm_num)
    norm_num at h
    exact h

/-- Two of the triple minors already exclude a fourfold branch intersection. -/
theorem branchScrollForward_no_fourfold (t : K)
    (hp : branchScrollMinor (branchScrollForward t) 0 1 2 = 0)
    (hq : branchScrollMinor (branchScrollForward t) 0 1 3 = 0) : False := by
  obtain ⟨h₁, h₂, _, _⟩ := branchScrollForward_minors t
  rw [h₁] at hp
  rw [h₂] at hq
  have hm : 2 * (t ^ 2 + 1) = 0 := by linear_combination hq - hp
  have ht : t ^ 2 + 1 = 0 := (mul_eq_zero.mp hm).resolve_left (by norm_num)
  have hz : t = 0 := by linear_combination (t + 1) * ht - hp
  norm_num [hz] at ht

end Uniruledness.AbelianCover
