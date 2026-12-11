import Uniruledness.AbelianCover.NormalizationComplexBranchInertia

/-!
# Identification of ordinary deck transformations with Kummer characters
-/

namespace Uniruledness.AbelianCover

noncomputable section

private abbrev R := rootsOfUnity 3 ℂ

/-- A primitive complex cube root gives the additive parameter of
the scalar group of cube roots. -/
def complexCubeRootAdditiveEquiv : ZMod 3 ≃+ Additive R := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / 3)
  let u := Units.mk0 ζ (Complex.exp_ne_zero _)
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hu : IsPrimitiveRoot u 3 := (IsPrimitiveRoot.coe_units_iff).mp hζ
  exact Eq.mp (congrArg (fun S : Subgroup ℂˣ => ZMod 3 ≃+ Additive ↥S) hu.zpowers_eq)
    hu.zmodEquivZPowers

/-- The ordinary deck group is `(ZMod 3)^3` after choosing a scalar
cube-root parameter. -/
def normalizationComplexDeckCharacterEquiv (e : ZMod 3 ≃+ Additive R) :
    Additive NormalizationComplexDeckGroup ≃+ CoverCharacter where
  toFun g j := e.symm (Additive.ofMul (g.toMul j))
  invFun a := Additive.ofMul (fun j => (e (a j)).toMul)
  left_inv g := congrArg Additive.ofMul (funext fun j =>
    congrArg Additive.toMul (e.apply_symm_apply (Additive.ofMul (g.toMul j))))
  right_inv a := funext fun j => e.symm_apply_apply (a j)
  map_add' g h := by
    funext j
    exact e.symm.map_add (Additive.ofMul (g.toMul j)) (Additive.ofMul (h.toMul j))

set_option maxHeartbeats 9000000 in
/-- The four actual complex inertia actions correspond to the
algebraic branch labels of the paper. -/
theorem normalizationComplexDeckCharacterEquiv_branchMultiplier
    (e : ZMod 3 ≃+ Additive R) (b : Fin 4) (a : ZMod 3) :
    normalizationComplexDeckCharacterEquiv e
      (Additive.ofMul (normalizationComplexBranchMultiplier b (e a).toMul)) = a • inertiaLabel b := by
  let μ : R := (e a).toMul
  have hNeg : e.symm (Additive.ofMul μ⁻¹) = -a := by
    change e.symm (-(e a)) = -a
    rw [map_neg, e.symm_apply_apply]
  have hZero : e.symm (Additive.ofMul (1 : R)) = 0 := e.symm.map_zero
  have hOne : e.symm (Additive.ofMul μ) = a := e.symm_apply_apply a
  funext j
  change e.symm (Additive.ofMul (if b = 3 then μ⁻¹ else if j.castSucc = b then μ else 1)) =
    a * inertiaLabel b j
  fin_cases b <;> fin_cases j <;> simp [inertiaLabel_table, Fin.castSucc, hNeg, hZero, hOne]

end

end Uniruledness.AbelianCover
