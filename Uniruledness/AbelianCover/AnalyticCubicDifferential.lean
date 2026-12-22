import Mathlib.Analysis.Calculus.FDeriv.Pow
import Uniruledness.AbelianCover.AnalyticMixedCubicCoordinates

/-!
# The differential of the local mixed cubic projection
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private abbrev V := I → ℂ

private def cubicDifferentialFactor (B : Finset I) (z : V (I := I)) (i : I) : ℂ :=
  if i ∈ B then (3 : ℕ) • z i ^ 2 else 1

/-- The complex Jacobian of the mixed cubic projection is diagonal. -/
def mixedCubicBaseDifferential (B : Finset I) (z : V (I := I)) : V (I := I) →L[ℂ] V (I := I) :=
  ContinuousLinearMap.pi fun i => cubicDifferentialFactor B z i • ContinuousLinearMap.proj i

theorem mixedCubicBaseCoordinates_hasFDerivAt (B : Finset I) (z : V (I := I)) :
    HasFDerivAt (mixedCubicBaseCoordinates B) (mixedCubicBaseDifferential B z) z := by
  unfold mixedCubicBaseDifferential
  rw [hasFDerivAt_pi]
  intro i
  let L : V (I := I) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hL : HasFDerivAt (fun w : V (I := I) => w i) L z := L.hasFDerivAt
  by_cases hi : i ∈ B
  · simpa only [mixedCubicBaseCoordinates, cubicDifferentialFactor, if_pos hi] using hL.pow 3
  · simpa only [mixedCubicBaseCoordinates, cubicDifferentialFactor, if_neg hi, one_smul] using hL

theorem mixedCubicBaseCoordinates_fderiv_apply (B : Finset I) (z v : V (I := I)) (i : I) :
    fderiv ℂ (mixedCubicBaseCoordinates B) z v i =
      if i ∈ B then (3 : ℂ) * z i ^ 2 * v i else v i := by
  rw [(mixedCubicBaseCoordinates_hasFDerivAt B z).fderiv]
  change (if i ∈ B then (3 : ℕ) • z i ^ 2 else 1) * v i = _
  by_cases hi : i ∈ B <;> simp [hi, nsmul_eq_mul]

/-- The projection is critical exactly when one of the ramified
coordinates vanishes. -/
theorem mixedCubicBaseCoordinates_fderiv_injective_iff (B : Finset I) (z : V (I := I)) :
    Function.Injective (fderiv ℂ (mixedCubicBaseCoordinates B) z) ↔ ∀ i ∈ B, z i ≠ 0 := by
  constructor
  · intro h i hi hZ
    have hVec : fderiv ℂ (mixedCubicBaseCoordinates B) z (Pi.single i 1) =
        fderiv ℂ (mixedCubicBaseCoordinates B) z 0 := by
      funext j
      rw [mixedCubicBaseCoordinates_fderiv_apply, mixedCubicBaseCoordinates_fderiv_apply]
      by_cases hj : j = i
      · subst j
        simp [hi, hZ]
      · simp [Pi.single_eq_of_ne hj]
    have hContr := congrFun (h hVec) i
    simpa using hContr
  · intro h v w hEq
    funext i
    have hAt := congrFun hEq i
    rw [mixedCubicBaseCoordinates_fderiv_apply, mixedCubicBaseCoordinates_fderiv_apply] at hAt
    by_cases hi : i ∈ B
    · simp only [if_pos hi] at hAt
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (3 : ℂ) ≠ 0) (pow_ne_zero 2 (h i hi))) hAt
    · simpa only [if_neg hi] using hAt

end

end Uniruledness.AbelianCover
