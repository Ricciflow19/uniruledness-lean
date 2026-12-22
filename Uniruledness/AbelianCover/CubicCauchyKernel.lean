import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The Cauchy kernel for a weighted cubic quotient
-/

namespace Uniruledness.AbelianCover

open Complex
open scoped BigOperators

noncomputable section

private theorem cubicRoot_moment {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (m : ℕ) :
    (∑ j : Fin 3, ξ ^ ((j : ℕ) * m)) = if 3 ∣ m then 3 else 0 := by
  have hCube : (ξ ^ m) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
  simp_rw [Nat.mul_comm _ m, pow_mul]
  by_cases hm : 3 ∣ m
  · have hw := (hξ.pow_eq_one_iff_dvd m).mpr hm
    simp [hw, hm]
  · have hw : ξ ^ m ≠ 1 := fun h => hm ((hξ.pow_eq_one_iff_dvd m).mp h)
    rw [ite_eq_right hm, Fin.sum_univ_three]
    have hPoly : ((ξ ^ m) ^ 0 + (ξ ^ m) ^ 1 + (ξ ^ m) ^ 2) * (ξ ^ m - 1) = 0 := by
      calc
        _ = (ξ ^ m) ^ 3 - 1 := by ring
        _ = 0 := by rw [hCube, sub_self]
    exact (mul_eq_zero.mp hPoly).resolve_right (sub_ne_zero.mpr hw)

/-- Averaging the usual Cauchy kernels over the cubic orbit, with the
inverse character as weight, produces the kernel in the cubic coordinate. -/
theorem cubicCauchyKernel_average {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : Fin 3)
    {z w : ℂ} (hne : z ^ 3 ≠ w ^ 3) :
    (∑ j : Fin 3, ξ ^ ((j : ℕ) * (3 - (a : ℕ))) * (z - ξ ^ (j : ℕ) * w)⁻¹) =
      3 * w ^ (a : ℕ) * (z ^ (2 - (a : ℕ)) * (z ^ 3 - w ^ 3)⁻¹) := by
  let d := 3 - (a : ℕ)
  let t (j : Fin 3) := ξ ^ (j : ℕ) * w
  have ht (j : Fin 3) : t j ^ 3 = w ^ 3 := by
    rw [show t j = ξ ^ (j : ℕ) * w from rfl, mul_pow, ← pow_mul, Nat.mul_comm (j : ℕ) 3,
      pow_mul, hξ.pow_eq_one, one_pow, one_mul]
  have hKernel (j : Fin 3) :
      (z - t j)⁻¹ = (z ^ 2 + z * t j + t j ^ 2) * (z ^ 3 - w ^ 3)⁻¹ := by
    have hFactor : (z - t j) * (z ^ 2 + z * t j + t j ^ 2) = z ^ 3 - w ^ 3 := by
      rw [← ht j]
      ring
    rw [← hFactor, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ (fun h => (sub_ne_zero.mpr hne) (by rw [← hFactor, h, mul_zero])),
      one_mul]
  have hExpand (j : Fin 3) :
      ξ ^ ((j : ℕ) * d) * (z ^ 2 + z * t j + t j ^ 2) =
        z ^ 2 * ξ ^ ((j : ℕ) * d) +
          (z * w) * ξ ^ ((j : ℕ) * (d + 1)) +
          w ^ 2 * ξ ^ ((j : ℕ) * (d + 2)) := by
    simp only [t, Nat.mul_add, Nat.mul_one, pow_add, mul_pow, pow_mul]
    ring
  change (∑ j : Fin 3, ξ ^ ((j : ℕ) * d) * (z - t j)⁻¹) = _
  simp_rw [hKernel, ← mul_assoc, hExpand, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, cubicRoot_moment hξ]
  fin_cases a <;> norm_num [d] <;> ring_nf <;> simp

end

end Uniruledness.AbelianCover
