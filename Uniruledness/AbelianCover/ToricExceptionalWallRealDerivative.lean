import Mathlib.Analysis.Complex.Trigonometric
import Uniruledness.AbelianCover.ExceptionalWallSpinAction
import Uniruledness.AbelianCover.ToricExceptionalWallJacobian

/-!
# The real coordinate rotations of the exceptional-wall derivative
-/

namespace Uniruledness.AbelianCover

open Module

noncomputable section

private abbrev I := Fin 3 × Fin 2
private abbrev V := Fin 3 → ℂ
private abbrev E := I → ℝ

/-- The ordered real and imaginary coordinate axes on the three complex planes. -/
def exceptionalWallRealBasis : Basis I ℝ E := Pi.basisFun ℝ I

private theorem exceptionalWallRealBasis_apply (j k : I) :
    exceptionalWallRealBasis j k = if k = j then 1 else 0 := by
  by_cases h : k = j
  · subst k
    simp [exceptionalWallRealBasis, Pi.basisFun_apply]
  · simp [exceptionalWallRealBasis, Pi.basisFun_apply, Pi.single_apply, h, Ne.symm h]

/-- The negative Euclidean quadratic form used for the real Spin group. -/
def exceptionalWallQuadraticForm : QuadraticForm ℝ E :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : I => (-1 : ℝ))

theorem exceptionalWallRealBasis_unit (j : I) :
    exceptionalWallQuadraticForm (exceptionalWallRealBasis j) = -1 := by
  rw [exceptionalWallQuadraticForm, QuadraticMap.weightedSumSquares_apply]
  rw [Finset.sum_eq_single j]
  · simp [exceptionalWallRealBasis_apply]
  · intro k _ hk
    simp [exceptionalWallRealBasis_apply, hk]
  · simp

theorem exceptionalWallRealBasis_orthogonal :
    Pairwise fun j k => exceptionalWallQuadraticForm.IsOrtho
      (exceptionalWallRealBasis j) (exceptionalWallRealBasis k) := by
  intro j k hjk
  rw [QuadraticMap.isOrtho_def]
  simp only [exceptionalWallQuadraticForm, QuadraticMap.weightedSumSquares_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases haj : a = j
  · subst a
    simp [exceptionalWallRealBasis_apply, hjk]
  · simp [exceptionalWallRealBasis_apply, haj]

/-- The equator in the overlap of the two affine exceptional-wall charts. -/
def exceptionalWallCircle (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

theorem exceptionalWallCircle_ne_zero (t : ℝ) : exceptionalWallCircle t ≠ 0 :=
  Complex.exp_ne_zero _

private theorem toricExceptionalWallDiagonal_circle (t : ℝ) (i : Fin 3) :
    toricExceptionalWallDiagonal (exceptionalWallCircle t) i =
      Complex.exp (((2 * exceptionalWallSpinHalfAngle t i : ℝ) : ℂ) * Complex.I) := by
  fin_cases i
  · change Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) ^ 2 =
      Complex.exp (((2 * (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I)
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · change (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))⁻¹ =
      Complex.exp (((2 * (-Real.pi * t) : ℝ) : ℂ) * Complex.I)
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  · change -(Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) ^ 2)⁻¹ =
      Complex.exp (((2 * (Real.pi / 2 - 2 * Real.pi * t) : ℝ) : ℂ) * Complex.I)
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
    rw [show (((2 * (Real.pi / 2 - 2 * Real.pi * t) : ℝ) : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I - 2 * (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) by
      push_cast
      ring, sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
    norm_num

/-- Express a real or imaginary coordinate axis as a complex vector. -/
def exceptionalWallComplexAxis (j : I) : V :=
  Pi.single j.1 (if j.2 = 0 then 1 else Complex.I)

/-- The real coordinates of a complex tangent vector in the ordinary charts. -/
def exceptionalWallRealCoordinates (v : V) (j : I) : ℝ :=
  if j.2 = 0 then (v j.1).re else (v j.1).im

/-- On the equator, the three complex multipliers of the derivative give
the six real columns of the Spin path's rotation matrix. -/
theorem toricExceptionalWallDerivative_real_column (t : ℝ) (i : Fin 3) (j : Fin 2) :
    exceptionalWallRealCoordinates
        (toricExceptionalWallDerivative (exceptionalWallCircle t) (exceptionalWallComplexAxis (i, j))) =
      exceptionalWallRotatedAxis exceptionalWallRealBasis t i j := by
  funext a
  obtain ⟨k, l⟩ := a
  have hDer := toricExceptionalWallDerivative_apply (exceptionalWallCircle t)
    (exceptionalWallComplexAxis (i, j)) k
  rw [toricExceptionalWallDiagonal_circle] at hDer
  rw [exceptionalWallRealCoordinates, hDer]
  by_cases hk : k = i
  · subst k
    have hRe := Complex.exp_ofReal_mul_I_re (2 * exceptionalWallSpinHalfAngle t i)
    have hIm := Complex.exp_ofReal_mul_I_im (2 * exceptionalWallSpinHalfAngle t i)
    push_cast at hRe hIm
    fin_cases j <;> fin_cases l <;>
      simp [exceptionalWallComplexAxis, exceptionalWallRotatedAxis, exceptionalWallRealBasis_apply,
        Complex.mul_re, Complex.mul_im, hRe, hIm, smul_eq_mul]
  · fin_cases j <;>
      simp [exceptionalWallComplexAxis, exceptionalWallRotatedAxis,
        exceptionalWallRealBasis_apply, Pi.single_apply, hk, Ne.symm hk, smul_eq_mul]

end

end Uniruledness.AbelianCover
