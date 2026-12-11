import Uniruledness.AbelianCover.NormalizationDeckCharacterComparison
import Uniruledness.AbelianCover.NormalizationRectangleMeridianLift

/-!
# The cube-root character parameter normalized by the positive meridian
-/

namespace Uniruledness.AbelianCover

noncomputable section

private abbrev R := rootsOfUnity 3 ℂ

private theorem normalizationPositiveCubeRoot_ne_one : normalizationPositiveCubeRoot ≠ (1 : R) := by
  intro h
  have hValue := congrArg (fun μ : R => (μ.val : ℂ)) h
  change Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = 1 at hValue
  have hExp : (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I / 3 := by
    push_cast
    ring
  rw [hExp] at hValue
  have hPrim := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hDiv := hPrim.dvd_of_pow_eq_one 1 (by simpa only [pow_one] using hValue)
  norm_num at hDiv

private def cubeRootParameter : ZMod 3 :=
  complexCubeRootAdditiveEquiv.symm (Additive.ofMul normalizationPositiveCubeRoot)

private theorem cubeRootParameter_ne_zero : cubeRootParameter ≠ 0 := by
  intro h
  have hEq : complexCubeRootAdditiveEquiv cubeRootParameter = Additive.ofMul normalizationPositiveCubeRoot :=
    complexCubeRootAdditiveEquiv.apply_symm_apply _
  rw [h, map_zero] at hEq
  exact normalizationPositiveCubeRoot_ne_one (congrArg Additive.toMul hEq.symm)

private def cubeRootParameterScaling : ZMod 3 ≃+ ZMod 3 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact
    { toFun := fun z => cubeRootParameter * z
      invFun := fun z => cubeRootParameter⁻¹ * z
      left_inv := fun z => by rw [← mul_assoc, inv_mul_cancel₀ cubeRootParameter_ne_zero, one_mul]
      right_inv := fun z => by rw [← mul_assoc, mul_inv_cancel₀ cubeRootParameter_ne_zero, one_mul]
      map_add' := fun a b => mul_add _ _ _ }

/-- The scalar cube-root parameter that sends one to the positive root. -/
def normalizationPositiveCubeRootCharacter : ZMod 3 ≃+ Additive R :=
  cubeRootParameterScaling.trans complexCubeRootAdditiveEquiv

@[simp] theorem normalizationPositiveCubeRootCharacter_one :
    (normalizationPositiveCubeRootCharacter 1).toMul = normalizationPositiveCubeRoot := by
  change (complexCubeRootAdditiveEquiv (cubeRootParameter * 1)).toMul = _
  rw [mul_one]
  exact congrArg Additive.toMul (complexCubeRootAdditiveEquiv.apply_symm_apply (Additive.ofMul normalizationPositiveCubeRoot))

end

end Uniruledness.AbelianCover
