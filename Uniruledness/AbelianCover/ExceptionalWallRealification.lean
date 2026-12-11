import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.RingTheory.Norm.Transitivity
import Uniruledness.AbelianCover.ToricExceptionalWallRealDerivative

/-!
# Realification of the three complex tangent coordinates
-/

namespace Uniruledness.AbelianCover

open CliffordAlgebra

noncomputable section

private abbrev J := Fin 3 × Fin 2
private abbrev V := Fin 3 → ℂ
private abbrev E := J → ℝ

/-- Read the real and imaginary parts of the three complex coordinates. -/
def exceptionalWallComplexToReal : V ≃L[ℝ] E where
  toFun := exceptionalWallRealCoordinates
  invFun v k := (v (k, 0) : ℂ) + (v (k, 1) : ℂ) * Complex.I
  left_inv v := by
    funext k
    simpa [exceptionalWallRealCoordinates] using Complex.re_add_im (v k)
  right_inv v := by
    funext a
    obtain ⟨k, l⟩ := a
    fin_cases l <;> simp [exceptionalWallRealCoordinates, Complex.mul_re, Complex.mul_im]
  map_add' v w := by
    funext a
    by_cases ha : a.2 = 0 <;> simp [exceptionalWallRealCoordinates, ha]
  map_smul' r v := by
    funext a
    by_cases ha : a.2 = 0 <;>
      simp [exceptionalWallRealCoordinates, ha, Complex.real_smul, Complex.mul_re, Complex.mul_im, smul_eq_mul]
  continuous_toFun := by
    apply continuous_pi
    intro a
    by_cases ha : a.2 = 0
    · simpa [exceptionalWallRealCoordinates, ha, Function.comp_def] using Complex.continuous_re.comp (continuous_apply a.1)
    · simpa [exceptionalWallRealCoordinates, ha, Function.comp_def] using Complex.continuous_im.comp (continuous_apply a.1)
  continuous_invFun := by
    apply continuous_pi
    intro k
    exact (Complex.continuous_ofReal.comp (continuous_apply (k, 0))).add
      ((Complex.continuous_ofReal.comp (continuous_apply (k, 1))).mul continuous_const)

theorem exceptionalWallComplexToReal_apply (v : V) :
    exceptionalWallComplexToReal v = exceptionalWallRealCoordinates v :=
  rfl

/-- The negative Euclidean form is anisotropic. -/
theorem exceptionalWallQuadraticForm_eq_zero_iff (v : E) :
    exceptionalWallQuadraticForm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hSum : ∑ j : J, v j * v j = 0 := by
      simpa [exceptionalWallQuadraticForm, QuadraticMap.weightedSumSquares_apply, neg_one_smul,
        Finset.sum_neg_distrib] using h
    funext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (v k))).mp hSum j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hj).elim id id
  · rintro rfl
    exact map_zero _

/-- The Clifford generators faithfully represent the six real coordinate
directions. -/
theorem exceptionalWallCliffordVector_injective :
    Function.Injective (ι exceptionalWallQuadraticForm) := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  intro v w h
  have hι : ι exceptionalWallQuadraticForm (v - w) = 0 := by rw [map_sub, h, sub_self]
  have hQ : exceptionalWallQuadraticForm (v - w) = 0 := by
    apply FaithfulSMul.algebraMap_injective ℝ (CliffordAlgebra exceptionalWallQuadraticForm)
    rw [← ι_sq_scalar, hι, zero_mul, map_zero]
  exact sub_eq_zero.mp ((exceptionalWallQuadraticForm_eq_zero_iff _).mp hQ)

theorem exceptionalWallQuadraticForm_realCoordinates (v : V) :
    exceptionalWallQuadraticForm (exceptionalWallRealCoordinates v) = -∑ i, ‖v i‖ ^ 2 := by
  rw [exceptionalWallQuadraticForm, QuadraticMap.weightedSumSquares_apply, Fintype.sum_prod_type,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  simp [exceptionalWallRealCoordinates, neg_one_smul] <;> ring

/-- The standard real inner product is preserved by the transition
along the equator, so the two local Euclidean metrics agree there. -/
theorem toricExceptionalWallDerivative_preservesQuadraticForm
    (z : Metric.sphere (0 : ℂ) 1) (v : V) :
    exceptionalWallQuadraticForm
        (exceptionalWallRealCoordinates (toricExceptionalWallDerivative z.val v)) =
      exceptionalWallQuadraticForm (exceptionalWallRealCoordinates v) := by
  have hz : ‖z.val‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using z.property
  have hDiagonal (i : Fin 3) : ‖toricExceptionalWallDiagonal z.val i‖ = 1 := by
    fin_cases i <;> simp [toricExceptionalWallDiagonal, norm_pow, norm_inv, hz]
  rw [exceptionalWallQuadraticForm_realCoordinates, exceptionalWallQuadraticForm_realCoordinates]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [toricExceptionalWallDerivative_apply, norm_mul, hDiagonal i, one_mul]

/-- The equatorial wall transition preserves the real orientation. -/
theorem toricExceptionalWallDerivative_real_det (z : Metric.sphere (0 : ℂ) 1) :
    ((toricExceptionalWallDerivative z.val).toLinearMap.restrictScalars ℝ).det = 1 := by
  have hNorm : ‖z.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using z.property
  have hz : z.val ≠ 0 := by
    intro h
    simpa [h] using hNorm
  have hDet : (toricExceptionalWallDerivative z.val).toLinearMap.det = -z.val⁻¹ := by
    rw [← (toricExceptionalWallTransition_hasFDerivAt z.val hz).fderiv, toricExceptionalWallTransition_det z.val hz]
  rw [LinearMap.det_restrictScalars, complex_algebraNorm_eq_normSq, Complex.normSq_eq_norm_sq,
    hDet, norm_neg, norm_inv, hNorm, inv_one, one_pow]

end

end Uniruledness.AbelianCover
