import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Uniruledness.AbelianCover.ToricExceptionalWallTransition

/-!
# The holomorphic Jacobian on the exceptional wall
-/

namespace Uniruledness.AbelianCover

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- The diagonal coefficients of the derivative on the exceptional axis. -/
def toricExceptionalWallDiagonal (z : ℂ) : V :=
  ![z ^ 2, z⁻¹, -(z ^ 2)⁻¹]

/-- The linear map represented by the diagonal coefficients in the usual coordinates. -/
def toricExceptionalWallDerivative (z : ℂ) : V →L[ℂ] V :=
  ContinuousLinearMap.pi fun i => toricExceptionalWallDiagonal z i • ContinuousLinearMap.proj i

theorem toricExceptionalWallDerivative_apply (z : ℂ) (v : V) (i : Fin 3) :
    toricExceptionalWallDerivative z v i = toricExceptionalWallDiagonal z i * v i :=
  rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full derivative of the wall transition is diagonal along the exceptional axis. -/
theorem toricExceptionalWallTransition_hasFDerivAt (z : ℂ) (hz : z ≠ 0) :
    HasFDerivAt toricExceptionalWallTransition (toricExceptionalWallDerivative z) (![0, 0, z] : V) := by
  let u : V := ![0, 0, z]
  let P (i : Fin 3) : V →L[ℂ] ℂ := ContinuousLinearMap.proj i
  let d := toricExceptionalWallDiagonal z
  have h₀ : HasFDerivAt (fun v : V => v 0 * v 2 ^ 2) (d 0 • P 0) u := by
    have h := ((P 0).hasFDerivAt (x := u)).mul (((P 2).hasFDerivAt (x := u)).pow 2)
    refine h.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [P, u, d, toricExceptionalWallDiagonal, smul_eq_mul]
  have h₂ : HasFDerivAt (fun v : V => (v 2)⁻¹) (d 2 • P 2) u := by
    have hInv : HasFDerivAt (fun w : ℂ => w⁻¹) (ContinuousLinearMap.toSpanSingleton ℂ (d 2)) (P 2 u) :=
      hasFDerivAt_inv hz
    have hLinear : (ContinuousLinearMap.toSpanSingleton ℂ (d 2)).comp (P 2) = d 2 • P 2 := by
      apply ContinuousLinearMap.ext
      intro v
      change P 2 v * d 2 = d 2 * P 2 v
      exact mul_comm _ _
    have h := hInv.comp u ((P 2).hasFDerivAt (x := u))
    rw [hLinear] at h
    exact h
  have h₁ : HasFDerivAt (fun v : V => v 1 * (v 2)⁻¹) (d 1 • P 1) u := by
    have h := ((P 1).hasFDerivAt (x := u)).mul h₂
    refine h.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [P, u, d, toricExceptionalWallDiagonal, smul_eq_mul]
  have hAll (i : Fin 3) : HasFDerivAt (fun v => toricExceptionalWallTransition v i) (d i • P i) u := by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  exact hasFDerivAt_pi.mpr hAll

/-- In the usual coordinate coframes the determinant of the transition
along the exceptional axis is the Laurent unit `-z⁻¹`. -/
theorem toricExceptionalWallTransition_det (z : ℂ) (hz : z ≠ 0) :
    (fderiv ℂ toricExceptionalWallTransition (![0, 0, z] : V)).toLinearMap.det = -z⁻¹ := by
  let D := toricExceptionalWallDerivative z
  let d := toricExceptionalWallDiagonal z
  let B := Pi.basisFun ℂ (Fin 3)
  have hMatrix : LinearMap.toMatrix B B D.toLinearMap = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Matrix.diagonal_apply]
    change d i * (B j) i = _
    simp [B, Pi.basisFun_apply, Pi.single_apply]
  rw [(toricExceptionalWallTransition_hasFDerivAt z hz).fderiv, ← LinearMap.det_toMatrix B, hMatrix, Matrix.det_diagonal, Fin.prod_univ_three]
  change z ^ 2 * z⁻¹ * -(z ^ 2)⁻¹ = -z⁻¹
  calc
    _ = -(z ^ 2 * (z ^ 2)⁻¹) * z⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hz), neg_one_mul]

end

end Uniruledness.AbelianCover
