import Mathlib.Analysis.Calculus.Deriv.ZPow
import Uniruledness.AbelianCover.CanonicalCubeProjectionDensity

/-!
# The complex Jacobian of an integral monomial coordinate change
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I → ℂ

/-- The monomial map of an integral exponent matrix on the complex torus. -/
def toricMonomialMap (A : Matrix I I ℤ) (z : V) : V :=
  fun i => ∏ j, z j ^ A i j

private def toricMonomialCoordinateDerivative (A : Matrix I I ℤ) (z : V) (i j : I) : V →L[ℂ] ℂ :=
  ((A i j : ℂ) * z j ^ (A i j - 1)) • ContinuousLinearMap.proj j

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary Jacobian in coordinates is obtained from the
logarithmic exponent matrix by scaling rows and columns. -/
theorem toricMonomialMap_jacobian (A : Matrix I I ℤ) (z : V) (hz : ∀ j, z j ≠ 0) :
    complexChartTransitionMatrix (toricMonomialMap A) z =
      diagonal (toricMonomialMap A z) * (Int.castRingHom ℂ).mapMatrix A *
        diagonal (fun j => (z j)⁻¹) := by
  let D := toricMonomialCoordinateDerivative A z
  have hD (i j : I) : HasFDerivAt (fun w : V => w j ^ A i j) (D i j) z := by
    let L : V →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have h := (hasDerivAt_zpow (A i j) (z j) (.inl (hz j))).hasFDerivAt.comp z L.hasFDerivAt
    refine h.congr_fderiv ?_
    ext w
    change w j * ((A i j : ℂ) * z j ^ (A i j - 1)) =
      ((A i j : ℂ) * z j ^ (A i j - 1)) * w j
    exact mul_comm _ _
  let J (i : I) := ∑ j : I, (∏ l ∈ Finset.univ.erase j, z l ^ A i l) • D i j
  have hJ : HasFDerivAt (toricMonomialMap A) (ContinuousLinearMap.pi J) z := by
    rw [hasFDerivAt_pi]
    intro i
    exact HasFDerivAt.finsetProd (u := Finset.univ) fun j _ => hD i j
  ext i j
  rw [complexChartTransitionMatrix, hJ.fderiv, LinearMap.toMatrix'_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  change J i (Pi.single j 1) = _
  have hApply (l : I) :
      D i l (Pi.single j 1) = ((A i l : ℂ) * z l ^ (A i l - 1)) * (Pi.single j 1 : V) l := rfl
  simp only [J, sum_apply, smul_apply, smul_eq_mul, hApply]
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, mul_one, zpow_sub_one₀ (hz j)]
    have hErase :
        (∏ l ∈ Finset.univ.erase j, z l ^ A i l) * z j ^ A i j = toricMonomialMap A z i :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ j)
    change _ = toricMonomialMap A z i * (A i j : ℂ) * (z j)⁻¹
    rw [← hErase]
    ring
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, mul_zero, mul_zero]
  · exact fun h => (h (Finset.mem_univ j)).elim

/-- The determinant of the toric monomial Jacobian is the determinant
of the exponent matrix times the ratio of the coordinate products. -/
theorem toricMonomialMap_jacobian_det (A : Matrix I I ℤ) (z : V) (hz : ∀ j, z j ≠ 0) :
    (complexChartTransitionMatrix (toricMonomialMap A) z).det =
      (A.det : ℂ) * (∏ i, toricMonomialMap A z i) / ∏ j, z j := by
  rw [toricMonomialMap_jacobian A z hz, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal, ← RingHom.map_det, Finset.prod_inv_distrib, div_eq_mul_inv]
  congr 1
  exact mul_comm _ _

end

end Uniruledness.AbelianCover
