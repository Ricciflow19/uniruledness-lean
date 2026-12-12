import Uniruledness.AbelianCover.ExplicitBranchChartValues
import Uniruledness.AbelianCover.ExplicitToricPolynomialCharts
import Uniruledness.AbelianCover.WallComplexAffineAxis

/-!
# Branch sections on the walls dual to Q and H
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

/-- Wall 9 has degree one against Q and zero against P and H. -/
theorem toricCoordinateWall_Q_degrees :
    (indexedWallRelation 9).curveClass = ⟨0, 1, 0⟩ := by decide

/-- Wall 3 has degree one against H and zero against P and Q. -/
theorem toricCoordinateWall_H_degrees :
    (indexedWallRelation 3).curveClass = ⟨0, 0, 1⟩ := by decide

set_option maxHeartbeats 4000000 in
/-- All four branch sections have value one on both affine charts of the Q wall. -/
theorem toricCoordinateWall_Q_branch_value (e : Fin 2) (b : Fin 4) (z : ℂ) :
    MvPolynomial.aeval (wallComplexAffineAxis 9 e z) (hBranchPolynomialSection ℂ (wallChart 9 e) b) = 1 := by
  let f : MvPolynomial (Fin 3) ℂ →+* ℂ := (MvPolynomial.aeval (wallComplexAffineAxis 9 e z)).toRingHom
  change f (maximalChartRingEquiv ℂ (wallChart 9 e) ((hBranchSection ℂ b).onChart (wallChart 9 e))) = _
  rw [hBranchSection_map_chartValue f]
  have hf (j : Fin 3) : f (MvPolynomial.X j) = if j = 0 then z else 0 := by
    change MvPolynomial.aeval (wallComplexAffineAxis 9 e z) (MvPolynomial.X j) = _
    rw [MvPolynomial.aeval_X, wallComplexAffineAxis_apply, show wallAxis 9 e = 0 by fin_cases e <;> decide]
  simp only [hf]
  have left : wallChart 9 0 = 6 := by decide
  have right : wallChart 9 1 = 7 := by decide
  fin_cases e <;> fin_cases b <;>
    norm_num [left, right, hBranchChartValue, hBranchExponentTable, hBranchCoefficient,
      Fin.sum_univ_succ, Fin.prod_univ_three]

set_option maxHeartbeats 4000000 in
/-- The finite chart of the H wall has branch tuple (z,z,z+1,z+3). -/
theorem toricCoordinateWall_H_branch_value_left (b : Fin 4) (z : ℂ) :
    MvPolynomial.aeval (wallComplexAffineAxis 3 0 z) (hBranchPolynomialSection ℂ (wallChart 3 0) b) =
      z + (![0, 0, 1, 3] : Fin 4 → ℂ) b := by
  let f : MvPolynomial (Fin 3) ℂ →+* ℂ := (MvPolynomial.aeval (wallComplexAffineAxis 3 0 z)).toRingHom
  change f (maximalChartRingEquiv ℂ (wallChart 3 0) ((hBranchSection ℂ b).onChart (wallChart 3 0))) = _
  rw [hBranchSection_map_chartValue f]
  have hf (j : Fin 3) : f (MvPolynomial.X j) = if j = 2 then z else 0 := by
    change MvPolynomial.aeval (wallComplexAffineAxis 3 0 z) (MvPolynomial.X j) = _
    rw [MvPolynomial.aeval_X, wallComplexAffineAxis_apply, show wallAxis 3 0 = 2 by decide]
  simp only [hf, show wallChart 3 0 = 2 by decide]
  fin_cases b <;> norm_num [hBranchChartValue, hBranchExponentTable, hBranchCoefficient,
      Fin.sum_univ_succ, Fin.prod_univ_three]

set_option maxHeartbeats 4000000 in
/-- The other affine chart of the H wall has branch tuple (1,1,1+z,1+3z). -/
theorem toricCoordinateWall_H_branch_value_right (b : Fin 4) (z : ℂ) :
    MvPolynomial.aeval (wallComplexAffineAxis 3 1 z) (hBranchPolynomialSection ℂ (wallChart 3 1) b) =
      1 + (![0, 0, 1, 3] : Fin 4 → ℂ) b * z := by
  let f : MvPolynomial (Fin 3) ℂ →+* ℂ := (MvPolynomial.aeval (wallComplexAffineAxis 3 1 z)).toRingHom
  change f (maximalChartRingEquiv ℂ (wallChart 3 1) ((hBranchSection ℂ b).onChart (wallChart 3 1))) = _
  rw [hBranchSection_map_chartValue f]
  have hf (j : Fin 3) : f (MvPolynomial.X j) = if j = 2 then z else 0 := by
    change MvPolynomial.aeval (wallComplexAffineAxis 3 1 z) (MvPolynomial.X j) = _
    rw [MvPolynomial.aeval_X, wallComplexAffineAxis_apply, show wallAxis 3 1 = 2 by decide]
  simp only [hf, show wallChart 3 1 = 7 by decide]
  fin_cases b <;> norm_num [hBranchChartValue, hBranchExponentTable, hBranchCoefficient,
      Fin.sum_univ_succ, Fin.prod_univ_three]

end Uniruledness.AbelianCover
