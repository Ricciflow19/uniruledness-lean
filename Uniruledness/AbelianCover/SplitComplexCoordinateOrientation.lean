import Uniruledness.AbelianCover.NormalizationConjugationOrientation
import Uniruledness.AbelianCover.NormalizationRealInvolutionChart

/-!
# Complex-compatible real split coordinates carry the complex orientation
-/

namespace Uniruledness.AbelianCover

open Function Set
open scoped ContDiff

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 3 → ℂ
private abbrev B := U × U

/-- Pair the real and imaginary ordinary coordinates into native complex
three-space. -/
def splitComplexCoordinateLinearEquiv : B ≃L[ℝ] V :=
  (show B ≃ₗ[ℝ] V from
    { toFun := fun p k => Complex.mk (p.1 k) (p.2 k)
      invFun := fun v => (fun k => (v k).re, fun k => (v k).im)
      left_inv := fun p => Prod.ext rfl rfl
      right_inv := fun v => funext fun k => Complex.ext rfl rfl
      map_add' := fun p q => by funext k; apply Complex.ext <;> rfl
      map_smul' := fun r p => by funext k; apply Complex.ext <;> simp }).toContinuousLinearEquiv

theorem splitComplexCoordinateLinearEquiv_rotation (u : B) :
    splitComplexCoordinateLinearEquiv (-u.2, u.1) = Complex.I • splitComplexCoordinateLinearEquiv u := by
  funext k
  apply Complex.ext <;> simp [splitComplexCoordinateLinearEquiv, Complex.mul_re, Complex.mul_im]

/-- A real linear map commuting with multiplication by the imaginary
unit is the restriction of a complex linear map. -/
def complexLinearMap_of_commutes_I (D : V →L[ℝ] V)
    (hI : ∀ v, D (Complex.I • v) = Complex.I • D v) : V →ₗ[ℂ] V where
  toFun := D
  map_add' := map_add D
  map_smul' r v := by
    have hDecomp (w : V) : r • w = r.re • w + r.im • (Complex.I • w) := by
      funext k
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
    rw [hDecomp v, map_add, map_smul, map_smul, hI, ← hDecomp]
    rfl

/-- An invertible real linear endomorphism commuting with multiplication
by the complex unit has positive real determinant. -/
theorem complexLinear_real_det_pos_of_commutes_I (D : V →L[ℝ] V)
    (hI : ∀ v, D (Complex.I • v) = Complex.I • D v)
    (hNZ : D.toLinearMap.det ≠ 0) :
    0 < D.toLinearMap.det := by
  let K := complexLinearMap_of_commutes_I D hI
  have hEq : D.toLinearMap = K.restrictScalars ℝ := rfl
  rw [hEq, LinearMap.det_restrictScalars, complex_algebraNorm_eq_normSq] at hNZ ⊢
  exact lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hNZ)

/-- The real split reflection derivative, interpreted as a native
complex-coordinate derivative, preserves complex orientation. -/
theorem splitComplexCoordinateDerivative_det_pos (D : V →L[ℝ] B)
    (hComplex : ∀ v, D (Complex.I • v) = (-(D v).2, (D v).1))
    (hInjective : Injective D) :
    0 < (splitComplexCoordinateLinearEquiv.toContinuousLinearMap.comp D).toLinearMap.det := by
  let K := splitComplexCoordinateLinearEquiv.toContinuousLinearMap.comp D
  have hI (v : V) : K (Complex.I • v) = Complex.I • K v := by
    change splitComplexCoordinateLinearEquiv (D (Complex.I • v)) = Complex.I • splitComplexCoordinateLinearEquiv (D v)
    rw [hComplex, splitComplexCoordinateLinearEquiv_rotation]
  have hInj : Injective K := splitComplexCoordinateLinearEquiv.injective.comp hInjective
  have hNZ : K.toLinearMap.det ≠ 0 :=
    (LinearEquiv.ofBijective K.toLinearMap ⟨hInj, LinearMap.surjective_of_injective hInj⟩).isUnit_det'.ne_zero
  exact complexLinear_real_det_pos_of_commutes_I K hI hNZ

end

end Uniruledness.AbelianCover
