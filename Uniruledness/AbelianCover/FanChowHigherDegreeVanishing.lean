import Uniruledness.AbelianCover.ToricGeometricChowAdditive

/-!
# Products of positive-dimensional graded pieces above codimension three vanish
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

/-- The degree-three class is killed by every degree-one generator. -/
theorem chowGenerator_mul_top_zero (k : Fin 3) :
    chowGenerator k * chowBasisElement 7 = 0 := by
  have h := chowGenerator_relations.reduced.mul_top k
  fin_cases k <;> exact h

/-- Any degree-two element kills the normalized top class. -/
theorem fanChowCurves_mul_top_zero (x : fanChowCurves) : x.val * chowBasisElement 7 = 0 := by
  obtain ⟨p,hp⟩ := x.property
  rw [← hp]
  change (p 0 • chowBasisElement 4 + p 1 • chowBasisElement 5 + p 2 • chowBasisElement 6) * chowBasisElement 7 = 0
  have h (j k : Fin 3) : (chowGenerator j * chowGenerator k) * chowBasisElement 7 = 0 := by
    rw [mul_assoc,chowGenerator_mul_top_zero,mul_zero]
  have h4 : chowBasisElement 4 * chowBasisElement 7 = 0 := h 0 0
  have h5 : chowBasisElement 5 * chowBasisElement 7 = 0 := h 0 2
  have h6 : chowBasisElement 6 * chowBasisElement 7 = 0 := h 2 2
  simp only [add_mul,smul_mul_assoc,h4,h5,h6,zsmul_zero,add_zero]

/-- Multiplication of two degree-two elements vanishes. -/
theorem fanChowCurves_mul_zero (x y : fanChowCurves) : x.val * y.val = 0 := by
  obtain ⟨p,hp⟩ := x.property
  rw [← hp]
  change (p 0 • chowBasisElement 4 + p 1 • chowBasisElement 5 + p 2 • chowBasisElement 6) * y.val = 0
  have h (j k : Fin 3) : (chowGenerator j * chowGenerator k) * y.val = 0 := by
    rw [mul_assoc,chowGenerator_mul_fanChowCurves,mul_smul_comm,chowGenerator_mul_top_zero,zsmul_zero]
  have h4 : chowBasisElement 4 * y.val = 0 := h 0 0
  have h5 : chowBasisElement 5 * y.val = 0 := h 0 2
  have h6 : chowBasisElement 6 * y.val = 0 := h 2 2
  simp only [add_mul,smul_mul_assoc,h4,h5,h6,zsmul_zero,add_zero]

/-- The square of the normalized top class vanishes. -/
theorem chowTop_mul_top_zero : chowBasisElement 7 * chowBasisElement 7 = 0 := by
  change (chowGenerator 0 * chowGenerator 0 * chowGenerator 2) * chowBasisElement 7 = 0
  rw [mul_assoc,chowGenerator_mul_top_zero,mul_zero]

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance geometricVanishingIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance geometricVanishingProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance geometricVanishingNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

/-- The image of each actual divisor class kills the image of every
actual zero-cycle class, according to the dimension grading. -/
theorem toricGeometricFanDivisor_mul_top_zero (a : WeilDivisorClassGroup (X := toricScheme K))
    (z : ToricZeroChowGroup K) :
    (toricWeilFanChowEquiv K a).val * toricGeometricFanTopClass K z = 0 := by
  rw [toricWeilFanChowEquiv_basis_sum,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro k _
  change ((geometricWeilClassEquiv K).symm a k • chowGenerator k) *
    (toricZeroChowDegree K z • chowBasisElement 7) = 0
  rw [smul_mul_assoc,mul_smul_comm,chowGenerator_mul_top_zero,zsmul_zero,zsmul_zero]

theorem toricGeometricFanCurve_mul_top_zero (c : ToricCurveChowGroup K) (z : ToricZeroChowGroup K) :
    (toricGeometricFanCurveEquiv K c).val * toricGeometricFanTopClass K z = 0 := by
  change (toricGeometricFanCurveEquiv K c).val * (toricZeroChowDegree K z • chowBasisElement 7) = 0
  rw [mul_smul_comm,fanChowCurves_mul_top_zero,zsmul_zero]

theorem toricGeometricFanTop_mul_top_zero (z t : ToricZeroChowGroup K) :
    toricGeometricFanTopClass K z * toricGeometricFanTopClass K t = 0 := by
  change (toricZeroChowDegree K z • chowBasisElement 7) * (toricZeroChowDegree K t • chowBasisElement 7) = 0
  rw [smul_mul_assoc,mul_smul_comm,chowTop_mul_top_zero,zsmul_zero,zsmul_zero]

end

end Uniruledness.AbelianCover
