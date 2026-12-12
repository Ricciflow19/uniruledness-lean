import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Uniruledness.AbelianCover.ExceptionalWallRealification
import Uniruledness.AbelianCover.ToricExceptionalWallSpinObstruction

/-!
# Orthogonality and orientation of the exceptional equator transition
-/

namespace Uniruledness.AbelianCover

open Matrix

noncomputable section

private abbrev J := Fin 3 × Fin 2
private abbrev E := J → ℝ
private abbrev S := Metric.sphere (0 : ℂ) 1

theorem exceptionalWallUnitCirclePath_surjective : Function.Surjective exceptionalWallUnitCirclePath := by
  intro z
  let w : Circle := ⟨z.val, z.property⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective w
  refine ⟨t / (2 * Real.pi), Subtype.ext ?_⟩
  have hArg : 2 * Real.pi * (t / (2 * Real.pi)) = t := by
    field_simp [Real.pi_ne_zero]
  change Complex.exp (((2 * Real.pi * (t / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) = z.val
  rw [hArg]
  exact congrArg (Subtype.val : Circle → ℂ) ht

/-- The real coordinate matrix of the exceptional-wall Jacobian on the
equator. -/
def exceptionalWallEquatorMatrix (z : S) : Matrix J J ℝ :=
  fun a b => exceptionalWallRealCoordinates
    (toricExceptionalWallDerivative z.val (exceptionalWallComplexAxis b)) a

private def exceptionalWallRotationBlock (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

private theorem exceptionalWallRotationBlock_orthogonal (θ : ℝ) :
    exceptionalWallRotationBlock θ * (exceptionalWallRotationBlock θ)ᴴ = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [exceptionalWallRotationBlock, Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem exceptionalWallRotationBlock_det (θ : ℝ) : (exceptionalWallRotationBlock θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [exceptionalWallRotationBlock] <;> nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem exceptionalWallEquatorMatrix_eq_blocks (t : ℝ) :
    exceptionalWallEquatorMatrix (exceptionalWallUnitCirclePath t) =
      Matrix.reindexStarAlgEquiv ℝ ℝ (Equiv.prodComm (Fin 2) (Fin 3))
        (Matrix.blockDiagonal fun i => exceptionalWallRotationBlock (2 * exceptionalWallSpinHalfAngle t i)) := by
  ext a b
  obtain ⟨i, j⟩ := a
  obtain ⟨k, l⟩ := b
  change exceptionalWallRealCoordinates
      (toricExceptionalWallDerivative (exceptionalWallCircle t) (exceptionalWallComplexAxis (k, l))) (i, j) =
    (Matrix.blockDiagonal fun i => exceptionalWallRotationBlock (2 * exceptionalWallSpinHalfAngle t i)) (j, i) (l, k)
  rw [toricExceptionalWallDerivative_real_column, Matrix.blockDiagonal_apply]
  by_cases hik : i = k
  · subst k
    fin_cases j <;> fin_cases l <;>
      simp [exceptionalWallRotatedAxis, exceptionalWallRotationBlock, exceptionalWallRealBasis,
        Pi.basisFun_apply, Pi.single_apply]
  · fin_cases l <;>
      simp [exceptionalWallRotatedAxis, exceptionalWallRealBasis, Pi.basisFun_apply,
        Pi.single_apply, hik, Ne.symm hik]

theorem exceptionalWallEquatorMatrix_orthogonal (z : S) :
    exceptionalWallEquatorMatrix z * (exceptionalWallEquatorMatrix z)ᴴ = 1 := by
  obtain ⟨t, rfl⟩ := exceptionalWallUnitCirclePath_surjective z
  let B := Matrix.blockDiagonal fun i => exceptionalWallRotationBlock (2 * exceptionalWallSpinHalfAngle t i)
  let R := Matrix.reindexStarAlgEquiv ℝ ℝ (Equiv.prodComm (Fin 2) (Fin 3))
  have hB : B * Bᴴ = 1 := by
    dsimp only [B]
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    simp only [exceptionalWallRotationBlock_orthogonal]
    exact Matrix.blockDiagonal_one
  rw [exceptionalWallEquatorMatrix_eq_blocks]
  change R B * star (R B) = 1
  rw [← map_star, ← map_mul, Matrix.star_eq_conjTranspose, hB, map_one]

theorem exceptionalWallEquatorMatrix_det (z : S) : (exceptionalWallEquatorMatrix z).det = 1 := by
  obtain ⟨t, rfl⟩ := exceptionalWallUnitCirclePath_surjective z
  rw [exceptionalWallEquatorMatrix_eq_blocks]
  change (Matrix.reindex (Equiv.prodComm (Fin 2) (Fin 3)) (Equiv.prodComm (Fin 2) (Fin 3))
    (Matrix.blockDiagonal fun i => exceptionalWallRotationBlock (2 * exceptionalWallSpinHalfAngle t i))).det = 1
  rw [Matrix.det_reindex_self, Matrix.det_blockDiagonal]
  simp [exceptionalWallRotationBlock_det]

theorem exceptionalWallComplexToReal_axis (a : J) :
    exceptionalWallComplexToReal (exceptionalWallComplexAxis a) = exceptionalWallRealBasis a := by
  rw [exceptionalWallComplexToReal_apply]
  funext b
  obtain ⟨i, j⟩ := a
  obtain ⟨k, l⟩ := b
  by_cases hk : k = i
  · subst k
    fin_cases j <;> fin_cases l <;>
      simp [exceptionalWallRealCoordinates, exceptionalWallComplexAxis, exceptionalWallRealBasis,
        Pi.basisFun_apply, Pi.single_apply]
  · simp [exceptionalWallRealCoordinates, exceptionalWallComplexAxis, exceptionalWallRealBasis,
      Pi.basisFun_apply, Pi.single_apply, hk, Ne.symm hk]


/-- Matrix multiplication in the real basis agrees with applying the
complex tangent derivative and then taking its real coordinates. -/
theorem exceptionalWallEquatorMatrix_mulVec (z : S) (v : Fin 3 → ℂ) :
    exceptionalWallEquatorMatrix z *ᵥ exceptionalWallRealCoordinates v =
      exceptionalWallRealCoordinates (toricExceptionalWallDerivative z.val v) := by
  let R := exceptionalWallComplexToReal
  let A := (toricExceptionalWallDerivative z.val).toLinearMap.restrictScalars ℝ
  have hLin : (exceptionalWallEquatorMatrix z).mulVecLin =
      R.toLinearEquiv.toLinearMap.comp (A.comp R.symm.toLinearEquiv.toLinearMap) := by
    apply exceptionalWallRealBasis.ext
    intro j
    have hAxisInv : R.symm (exceptionalWallRealBasis j) = exceptionalWallComplexAxis j := by
      rw [← exceptionalWallComplexToReal_axis, R.symm_apply_apply]
    have hBasis : exceptionalWallRealBasis j = Pi.single j 1 := by
      simp [exceptionalWallRealBasis, Pi.basisFun_apply]
    simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply]
    change exceptionalWallEquatorMatrix z *ᵥ exceptionalWallRealBasis j =
      R (toricExceptionalWallDerivative z.val (R.symm (exceptionalWallRealBasis j)))
    rw [hAxisInv, hBasis, Matrix.mulVec_single_one] <;> rfl
  have h := congrArg (fun A : E →ₗ[ℝ] E => A (R v)) hLin
  change exceptionalWallEquatorMatrix z *ᵥ R v =
    R (toricExceptionalWallDerivative z.val (R.symm (R v))) at h
  rw [R.symm_apply_apply] at h
  exact h

end

end Uniruledness.AbelianCover
