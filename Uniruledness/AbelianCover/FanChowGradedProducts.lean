import Uniruledness.AbelianCover.FanChowCurvePairing

/-!
# Multiplication of the degree-one and degree-two fan subgroups
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

/-- The product of two divisor coordinate vectors is homogeneous of
degree two with these monomial coordinates. -/
theorem chowClass_mul_eq_curveMonomials (u v : Ray) :
    chowClass u * chowClass v =
      fanCurveMonomials ![u.x * v.x,
        u.x * v.y + u.y * v.x + u.x * v.z + u.z * v.x +
          2 * (u.y * v.y + u.y * v.z + u.z * v.y),
        u.z * v.z] := by
  let p := chowGenerator 0
  let q := chowGenerator 1
  let h := chowGenerator 2
  have r : ReducedChowRelations p q h := chowGenerator_relations.reduced
  simp [chowClass,fanCurveMonomials,zsmul_eq_mul,chowBasisElement,chowMonomial]
  push_cast
  change ((u.x : FanChowRing) * p + (u.y : FanChowRing) * q + (u.z : FanChowRing) * h) *
    ((v.x : FanChowRing) * p + (v.y : FanChowRing) * q + (v.z : FanChowRing) * h) =
    (u.x : FanChowRing) * (v.x : FanChowRing) * (p * p) +
      ((u.x : FanChowRing) * (v.y : FanChowRing) + (u.y : FanChowRing) * (v.x : FanChowRing) +
        (u.x : FanChowRing) * (v.z : FanChowRing) + (u.z : FanChowRing) * (v.x : FanChowRing) +
        2 * ((u.y : FanChowRing) * (v.y : FanChowRing) + (u.y : FanChowRing) * (v.z : FanChowRing) +
          (u.z : FanChowRing) * (v.y : FanChowRing))) * (p * h) +
      (u.z : FanChowRing) * (v.z : FanChowRing) * (h * h)
  linear_combination ((u.x : FanChowRing) * (v.y : FanChowRing) +
    (u.y : FanChowRing) * (v.x : FanChowRing)) * r.pq +
    ((u.y : FanChowRing) * (v.z : FanChowRing) + (u.z : FanChowRing) * (v.y : FanChowRing)) * r.qh +
    ((u.y : FanChowRing) * (v.y : FanChowRing)) * r.qq

theorem chowClass_mul_mem_fanChowCurves (u v : Ray) :
    chowClass u * chowClass v ∈ fanChowCurves :=
  ⟨_,(chowClass_mul_eq_curveMonomials u v).symm⟩

/-- A unit coordinate vector of divisor classes gives the
corresponding generator of the fan ring. -/
theorem chowClass_basisRay (k : Fin 3) :
    chowClass ⟨if k = 0 then 1 else 0,if k = 1 then 1 else 0,if k = 2 then 1 else 0⟩ =
      chowGenerator k := by
  fin_cases k <;> simp [chowClass]

set_option maxRecDepth 4096 in
theorem fanCurveDegreeVector_chowClass_mul (u v : Ray) (k : Fin 3) :
    fanCurveDegreeVector (chowClass u * chowClass v) k =
      ![(appendixACubicIntersections.pair u v).x,
        (appendixACubicIntersections.pair u v).y,
        (appendixACubicIntersections.pair u v).z] k := by
  change chowDegree (chowGenerator k * (chowClass u * chowClass v)) = _
  rw [mul_comm (chowGenerator k), ← chowClass_basisRay, chowDegree_class_triple]
  fin_cases k <;> simp [CubicIntersections.degree,Ray.dot]

/-- The product of a divisor generator and a degree-two fan
monomial is its degree times the normalized top generator. -/
theorem chowGenerator_mul_curve_basis (k : Fin 3) (j : Fin 3) :
    chowGenerator k * chowBasisElement (![4,5,6] j) =
      chowMultiplication k 7 (![4,5,6] j) • chowBasisElement 7 := by
  have h : (fun i => chowMultiplication k i (![4,5,6] j)) =
      coordinateVector 7 (chowMultiplication k 7 (![4,5,6] j)) := by
    funext i
    fin_cases k <;> fin_cases j <;> fin_cases i <;> decide
  rw [chowGenerator_mul_basisElement,h,chowCombination_coordinateVector]

theorem chowGenerator_mul_curveMonomials (k : Fin 3) (d : Fin 3 → ℤ) :
    chowGenerator k * fanCurveMonomials d =
      fanCurveDegreeVector (fanCurveMonomials d) k • chowBasisElement 7 := by
  have hMul (n : ℤ) (i : Fin 8) :
      chowGenerator k * (n • chowBasisElement i) = n • (chowGenerator k * chowBasisElement i) := by
    simp only [zsmul_eq_mul]
    ring
  change chowGenerator k * (d 0 • chowBasisElement 4 + d 1 • chowBasisElement 5 +
    d 2 • chowBasisElement 6) = _
  rw [fanCurveDegreeVector_monomials]
  have h0 : chowGenerator k * chowBasisElement 4 = chowMultiplication k 7 4 • chowBasisElement 7 :=
    chowGenerator_mul_curve_basis k 0
  have h1 : chowGenerator k * chowBasisElement 5 = chowMultiplication k 7 5 • chowBasisElement 7 :=
    chowGenerator_mul_curve_basis k 1
  have h2 : chowGenerator k * chowBasisElement 6 = chowMultiplication k 7 6 • chowBasisElement 7 :=
    chowGenerator_mul_curve_basis k 2
  simp only [mul_add,hMul,h0,h1,h2,smul_smul,← add_smul]
  congr 1
  fin_cases k <;> simp [chowMultiplication,coordinateVector] <;> ring

/-- Multiplication by any divisor generator on the homogeneous
degree-two subgroup is its intersection pairing times the top class. -/
theorem chowGenerator_mul_fanChowCurves (k : Fin 3) (z : fanChowCurves) :
    chowGenerator k * z.val = fanCurveDegreeVector z.val k • chowBasisElement 7 := by
  obtain ⟨d,hd⟩ := z.property
  rw [← hd]
  exact chowGenerator_mul_curveMonomials k d

end

end Uniruledness.AbelianCover
