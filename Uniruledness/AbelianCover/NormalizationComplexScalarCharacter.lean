import Uniruledness.AbelianCover.CubicDeckEigenspaces
import Uniruledness.AbelianCover.NormalizationDeckCharacterComparison

/-!
# Weights of the actual complex branch multipliers
-/

namespace Uniruledness.AbelianCover

open Complex
open scoped BigOperators

noncomputable section

/-- The cube-root parameter using a specified primitive root. -/
def complexCubeRootParameterOfPrimitive {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) :
    ZMod 3 ≃+ Additive (rootsOfUnity 3 ℂ) := by
  let u := Units.mk0 ξ (hξ.ne_zero (by decide))
  have hU : IsPrimitiveRoot u 3 := (IsPrimitiveRoot.coe_units_iff).mp hξ
  exact Eq.mp (congrArg (fun S : Subgroup ℂˣ => ZMod 3 ≃+ Additive ↥S) hU.zpowers_eq)
    hU.zmodEquivZPowers

private theorem parameter_transport_value {S T : Subgroup ℂˣ} (h : S = T)
    (e : ZMod 3 ≃+ Additive ↥S) (t : ZMod 3) :
    (((Eq.mp (congrArg (fun Q : Subgroup ℂˣ => ZMod 3 ≃+ Additive ↥Q) h) e t).toMul).val : ℂ) =
      ((e t).toMul.val : ℂ) := by
  cases h
  rfl

/-- The ordinary multiplier corresponding to an additive coordinate
is the primitive root to the representative exponent. -/
theorem complexCubeRootParameterOfPrimitive_value {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (t : ZMod 3) :
    ((complexCubeRootParameterOfPrimitive hξ t).toMul.val : ℂ) = ξ ^ t.val := by
  let u := Units.mk0 ξ (hξ.ne_zero (by decide))
  have hU : IsPrimitiveRoot u 3 := (IsPrimitiveRoot.coe_units_iff).mp hξ
  change (((Eq.mp (congrArg (fun Q : Subgroup ℂˣ => ZMod 3 ≃+ Additive ↥Q) hU.zpowers_eq)
    hU.zmodEquivZPowers t).toMul).val : ℂ) = _
  rw [parameter_transport_value hU.zpowers_eq hU.zmodEquivZPowers t]
  have he := hU.zmodEquivZPowers_apply_natCast t.val
  rw [ZMod.natCast_zmod_val] at he
  rw [he]
  simp [u]

/-- The exponent of a cotangent character on the given branch inertia. -/
def cubicBranchWeight (a : CoverCharacter) (b : Fin 4) : Fin 3 :=
  ⟨(∑ i : Fin 3, a i * inertiaLabel b i).val, ZMod.val_lt _⟩

/-- A branch multiplier with additive parameter `t` acts in the
character `a` by the expected power of the primitive cube root. -/
theorem cubicDeckWeight_branchMultiplier {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (a : CoverCharacter) (b : Fin 4) (t : ZMod 3) :
    cubicDeckWeight ξ a (normalizationComplexDeckCharacterEquiv (complexCubeRootParameterOfPrimitive hξ)
      (Additive.ofMul (normalizationComplexBranchMultiplier b
        (complexCubeRootParameterOfPrimitive hξ t).toMul))) =
      ξ ^ (t.val * (cubicBranchWeight a b : ℕ)) := by
  rw [normalizationComplexDeckCharacterEquiv_branchMultiplier]
  have hSum : (∑ i : Fin 3, a i * (t • inertiaLabel b) i) =
      t * (∑ i : Fin 3, a i * inertiaLabel b i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change a i * (t * inertiaLabel b i) = t * (a i * inertiaLabel b i)
    ring
  rw [cubicDeckWeight, hSum, ZMod.val_mul]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hξ.pow_eq_one

end

end Uniruledness.AbelianCover
