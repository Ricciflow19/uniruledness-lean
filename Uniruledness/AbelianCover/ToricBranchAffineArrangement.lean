import Uniruledness.AbelianCover.ExplicitBranchChartValues
import Uniruledness.AbelianCover.ToricComplexAnalyticManifold
import Uniruledness.AbelianCover.ToricComplexBranchComplement

/-!
# Four affine branch lines in a two-dimensional toric slice
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

def toricBranchArrangementSlope (b : Fin 4) : ℤ := ![0, 2, 1, 3] b

def toricBranchArrangementOffset (b : Fin 4) : ℤ := ![0, 1, 2, 5] b

theorem toricBranchArrangementSlope_injective : Function.Injective toricBranchArrangementSlope := by decide

set_option maxHeartbeats 10000000 in
/-- On the slice with second coordinate one, the branch sections are
the equations of four lines in the first and third coordinates. -/
theorem toricBranchArrangement_affine_branch_value (b : Fin 4) (x z : ℂ) :
    MvPolynomial.aeval (![x, 1, z] : Fin 3 → ℂ) (hBranchPolynomialSection ℂ 2 b) =
      z + (toricBranchArrangementSlope b : ℂ) * x + (toricBranchArrangementOffset b : ℂ) := by
  let f : MvPolynomial (Fin 3) ℂ →+* ℂ := (MvPolynomial.aeval (![x, 1, z] : Fin 3 → ℂ)).toRingHom
  change f (maximalChartRingEquiv ℂ 2 ((hBranchSection ℂ b).onChart 2)) = _
  rw [hBranchSection_map_chartValue f]
  have hf (j : Fin 3) : f (MvPolynomial.X j) = (![x, 1, z] : Fin 3 → ℂ) j := MvPolynomial.aeval_X _ _
  simp only [hf]
  fin_cases b <;> simp [hBranchChartValue, hBranchExponentTable, hBranchCoefficient,
    toricBranchArrangementSlope, toricBranchArrangementOffset, Fin.sum_univ_succ, Fin.prod_univ_three] <;> ring

/-- The first coordinate at which the two indicated branches meet. -/
def toricBranchArrangementCollision (b c : Fin 4) : ℚ :=
  ((toricBranchArrangementOffset c : ℚ) - (toricBranchArrangementOffset b : ℚ)) /
    ((toricBranchArrangementSlope b : ℚ) - (toricBranchArrangementSlope c : ℚ))

theorem toricBranchArrangementCollision_values :
    toricBranchArrangementCollision 0 1 = -1 / 2 ∧
    toricBranchArrangementCollision 0 2 = -2 ∧
    toricBranchArrangementCollision 0 3 = -5 / 3 ∧
    toricBranchArrangementCollision 1 2 = 1 ∧
    toricBranchArrangementCollision 1 3 = -4 ∧
    toricBranchArrangementCollision 2 3 = -3 / 2 := by
  norm_num [toricBranchArrangementCollision, toricBranchArrangementSlope, toricBranchArrangementOffset]

set_option maxHeartbeats 10000000 in
/-- The first-coordinate projection separates all six intersections. -/
theorem toricBranchArrangementCollision_injective_on_ordered_pairs :
    ∀ a b c d : Fin 4, a < b → c < d →
      toricBranchArrangementCollision a b = toricBranchArrangementCollision c d → a = c ∧ b = d := by
  intro a b c d hab hcd h
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num at hab <;> norm_num at hcd <;>
    norm_num [toricBranchArrangementCollision, toricBranchArrangementSlope, toricBranchArrangementOffset] at h <;>
    decide

set_option backward.isDefEq.respectTransparency false in
/-- The pairwise branch equations have the prescribed unique
intersection in the affine slice. -/
theorem toricBranchArrangement_mem_two_divisors_iff {b c : Fin 4} (h : b ≠ c) (x z : ℂ) :
    (toricComplexVertexMap 2 ![x, 1, z] ∈ toricComplexBranchDivisor b ∧
      toricComplexVertexMap 2 ![x, 1, z] ∈ toricComplexBranchDivisor c) ↔
    x = (toricBranchArrangementCollision b c : ℂ) ∧
      z = -((toricBranchArrangementSlope b : ℂ) * x + (toricBranchArrangementOffset b : ℂ)) := by
  have hSlope : (toricBranchArrangementSlope b : ℂ) - (toricBranchArrangementSlope c : ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hEq
    exact h (toricBranchArrangementSlope_injective (by exact_mod_cast hEq))
  rw [toricComplexBranchDivisor_chart 2 _ (toricComplexVertexMap_schemePoint 2) b,
    toricComplexBranchDivisor_chart 2 _ (toricComplexVertexMap_schemePoint 2) c,
    toricBranchArrangement_affine_branch_value, toricBranchArrangement_affine_branch_value]
  have hRat : (toricBranchArrangementCollision b c : ℂ) =
      ((toricBranchArrangementOffset c : ℂ) - (toricBranchArrangementOffset b : ℂ)) /
        ((toricBranchArrangementSlope b : ℂ) - (toricBranchArrangementSlope c : ℂ)) := by
    simp [toricBranchArrangementCollision]
  rw [hRat]
  constructor
  · rintro ⟨hb, hc⟩
    constructor
    · apply (eq_div_iff hSlope).mpr
      linear_combination hb - hc
    · linear_combination hb
  · rintro ⟨hx, hz⟩
    have hx' := (eq_div_iff hSlope).mp hx
    constructor
    · linear_combination hz
    · linear_combination hz - hx'

end

end Uniruledness.AbelianCover
