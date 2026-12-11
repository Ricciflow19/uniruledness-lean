import Uniruledness.AbelianCover.NormalizationDeckCharacterComparison
import Uniruledness.AbelianCover.NormalizationGlobalMeridianMonodromy

/-!
# The cube-root character parameter normalized by the positive meridian
-/

namespace Uniruledness.AbelianCover

open Set Path.Homotopic.Quotient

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
  have hDiv := hPrim.dvd_of_pow_eq_one 1 (by simpa only [pow_one, Nat.cast_ofNat] using hValue)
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
      left_inv := fun z => by
        change cubeRootParameter⁻¹ * (cubeRootParameter * z) = z
        rw [← mul_assoc, inv_mul_cancel₀ cubeRootParameter_ne_zero, one_mul]
      right_inv := fun z => by
        change cubeRootParameter * (cubeRootParameter⁻¹ * z) = z
        rw [← mul_assoc, mul_inv_cancel₀ cubeRootParameter_ne_zero, one_mul]
      map_add' := fun a b => mul_add _ _ _ }

/-- The scalar cube-root parameter that sends one to the positive root. -/
def normalizationPositiveCubeRootCharacter : ZMod 3 ≃+ Additive R :=
  cubeRootParameterScaling.trans complexCubeRootAdditiveEquiv

@[simp] theorem normalizationPositiveCubeRootCharacter_one :
    (normalizationPositiveCubeRootCharacter 1).toMul = normalizationPositiveCubeRoot := by
  change (complexCubeRootAdditiveEquiv (cubeRootParameter * 1)).toMul = _
  rw [mul_one]
  exact congrArg Additive.toMul (complexCubeRootAdditiveEquiv.apply_symm_apply (Additive.ofMul normalizationPositiveCubeRoot))

private abbrev D := ToricUnramifiedComplexPoints
private abbrev π := normalizationUnramifiedComplexProjection
private abbrev deckCharacter := normalizationComplexDeckCharacterEquiv normalizationPositiveCubeRootCharacter

/-- Actual unramified monodromy in the additive coordinates of the
three independent branch characters. -/
def normalizationMonodromyCharacter (o : D) (u : π ⁻¹' {o}) :
    Additive (FundamentalGroup D o) →+ CoverCharacter where
  toFun a := deckCharacter (Additive.ofMul ((normalizationUnramifiedComplexMonodromyHom o u a.toMul).unop))
  map_zero' := by
    change deckCharacter (Additive.ofMul ((normalizationUnramifiedComplexMonodromyHom o u 1).unop)) = 0
    rw [map_one, MulOpposite.unop_one]
    exact deckCharacter.map_zero
  map_add' a b := by
    change deckCharacter (Additive.ofMul ((normalizationUnramifiedComplexMonodromyHom o u (a.toMul * b.toMul)).unop)) =
      deckCharacter (Additive.ofMul ((normalizationUnramifiedComplexMonodromyHom o u a.toMul).unop)) +
      deckCharacter (Additive.ofMul ((normalizationUnramifiedComplexMonodromyHom o u b.toMul).unop))
    rw [map_mul, MulOpposite.unop_mul, mul_comm]
    exact deckCharacter.map_add _ _

/-- The character map has the same kernel as the deck monodromy. -/
theorem normalizationMonodromyCharacter_eq_zero_iff (o : D) (u : π ⁻¹' {o})
    (a : Additive (FundamentalGroup D o)) :
    normalizationMonodromyCharacter o u a = 0 ↔ normalizationUnramifiedComplexMonodromyHom o u a.toMul = 1 := by
  constructor
  · intro h
    have h' : Additive.ofMul ((normalizationUnramifiedComplexMonodromyHom o u a.toMul).unop) =
        (0 : Additive NormalizationComplexDeckGroup) :=
      deckCharacter.injective (h.trans deckCharacter.map_zero.symm)
    exact congrArg (fun v : Additive NormalizationComplexDeckGroup => MulOpposite.op v.toMul) h'
  · intro h
    change deckCharacter (Additive.ofMul ((normalizationUnramifiedComplexMonodromyHom o u a.toMul).unop)) = 0
    rw [h, MulOpposite.unop_one]
    exact deckCharacter.map_zero

/-- The actual rectangular meridian has the branch-character label
assigned to the puncture that it encloses. -/
theorem normalizationRectangleMeridian_character_of_reference (j : Fin 4) {o : D}
    (r : Path o (toricBranchLinePuncturedMap (toricBranchLineRectangleCellBase j))) (u : π ⁻¹' {o}) :
    normalizationMonodromyCharacter o u (Additive.ofMul (FundamentalGroup.fromPath
      (mk ((r.trans ((toricBranchLineRectangleCellLoop j).map toricBranchLinePuncturedMap.continuous)).trans r.symm)))) =
        inertiaLabel (Fin.rev j) := by
  change deckCharacter (Additive.ofMul ((normalizationUnramifiedComplexMonodromyHom o u
    (FundamentalGroup.fromPath (mk ((r.trans ((toricBranchLineRectangleCellLoop j).map
      toricBranchLinePuncturedMap.continuous)).trans r.symm)))).unop)) = _
  rw [normalizationRectangleMeridian_monodromy_of_reference, MulOpposite.unop_op]
  have h := normalizationComplexDeckCharacterEquiv_branchMultiplier normalizationPositiveCubeRootCharacter (Fin.rev j) 1
  rw [normalizationPositiveCubeRootCharacter_one, one_smul] at h
  exact h

end

end Uniruledness.AbelianCover
