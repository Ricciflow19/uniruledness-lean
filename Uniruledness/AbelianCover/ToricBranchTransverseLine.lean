import Uniruledness.AbelianCover.ExplicitBranchChartValues
import Uniruledness.AbelianCover.ToricComplexAnalyticManifold
import Uniruledness.AbelianCover.ToricComplexBranchComplement

/-!
# A transverse line of degree one for the branch divisors
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

/-- The four finite branch coordinates on the slice of vertex chart 2. -/
def toricBranchLineOffsets : Fin 4 → ℂ := ![0, 1, 2, 5]

theorem toricBranchLineOffsets_injective : Function.Injective toricBranchLineOffsets := by
  intro a b h
  fin_cases a <;> fin_cases b <;> norm_num [toricBranchLineOffsets] at h ⊢

set_option maxHeartbeats 8000000 in
theorem toricBranchLine_affine_branch_value (b : Fin 4) (z : ℂ) :
    MvPolynomial.aeval (![0, 1, z] : Fin 3 → ℂ) (hBranchPolynomialSection ℂ 2 b) =
      z + toricBranchLineOffsets b := by
  rw [hBranchPolynomialSection, hBranchSection_map_chartValue (MvPolynomial.aeval _).toRingHom]
  simp only [MvPolynomial.aeval_X]
  fin_cases b <;> simp [hBranchChartValue, hBranchExponentTable, hBranchCoefficient,
    toricBranchLineOffsets, Fin.sum_univ_succ, Fin.prod_univ_three] <;> ring

set_option maxHeartbeats 8000000 in
theorem toricBranchLine_infinity_branch_value (b : Fin 4) (t : ℂ) :
    MvPolynomial.aeval (![0, t, t] : Fin 3 → ℂ) (hBranchPolynomialSection ℂ 7 b) =
      1 + toricBranchLineOffsets b * t := by
  rw [hBranchPolynomialSection, hBranchSection_map_chartValue (MvPolynomial.aeval _).toRingHom]
  simp only [MvPolynomial.aeval_X]
  fin_cases b <;> simp [hBranchChartValue, hBranchExponentTable, hBranchCoefficient,
    toricBranchLineOffsets, Fin.sum_univ_succ, Fin.prod_univ_three] <;> ring

/-- The affine line meets each branch divisor at its one prescribed point. -/
theorem toricBranchLine_affine_mem_divisor_iff (b : Fin 4) (z : ℂ) :
    toricComplexVertexMap 2 ![0, 1, z] ∈ toricComplexBranchDivisor b ↔
      z = -toricBranchLineOffsets b := by
  rw [toricComplexBranchDivisor_chart 2 _ (toricComplexVertexMap_schemePoint 2),
    toricBranchLine_affine_branch_value, add_eq_zero_iff_eq_neg]

/-- The affine points of intersection are simple and pairwise distinct,
with the branch section derivative equal to one in the slice parameter. -/
theorem toricBranchLine_affine_has_simple_branch_points (b : Fin 4) :
    (∀ c : Fin 4, toricComplexVertexMap 2 ![0, 1, -toricBranchLineOffsets b] ∈
      toricComplexBranchDivisor c ↔ c = b) ∧
    HasDerivAt (fun z : ℂ => MvPolynomial.aeval (![0, 1, z] : Fin 3 → ℂ)
      (hBranchPolynomialSection ℂ 2 b)) 1 (-toricBranchLineOffsets b) := by
  constructor
  · intro c
    rw [toricBranchLine_affine_mem_divisor_iff]
    exact ⟨fun h => (toricBranchLineOffsets_injective (neg_injective h)).symm, fun h => by rw [h]⟩
  · simp only [toricBranchLine_affine_branch_value]
    exact (hasDerivAt_id _).add_const _

/-- The point of the second affine slice at infinity avoids all branches. -/
theorem toricBranchLine_infinity_mem_complement :
    toricComplexVertexMap 7 ![0, 0, 0] ∈ toricComplexBranchComplement := by
  rw [toricComplexBranchComplement_iff_avoids_divisors]
  intro b
  rw [toricComplexBranchDivisor_chart 7 _ (toricComplexVertexMap_schemePoint 7)]
  simpa only [toricBranchLine_infinity_branch_value, mul_zero, add_zero] using (one_ne_zero : (1 : ℂ) ≠ 0)

end

end Uniruledness.AbelianCover
