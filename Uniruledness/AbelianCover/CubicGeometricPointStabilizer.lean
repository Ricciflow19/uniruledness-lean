import Uniruledness.AbelianCover.BranchAlgebraCharacterAction
import Uniruledness.AbelianCover.BranchMixedChartDeckComparison

/-!
# Stabilizers of geometric points of a cubic branch algebra
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F]

private theorem cubicPoint_root_cube (a : Fin 3 → F)
    (x : CubicRootAlgebra a →ₐ[F] F) (i : Fin 3) :
    x (cubicRoot a i) ^ 3 = a i := by
  rw [← map_pow, cubicRoot_cube, x.commutes, Algebra.algebraMap_self_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Root scaling fixes a geometric point exactly when it acts trivially
on every nonvanishing root coordinate. -/
theorem cubicPoint_fixedByScale_iff (a t : Fin 3 → F) (ht : ∀ i, t i ^ 3 = 1)
    (x : CubicRootAlgebra a →ₐ[F] F) :
    x.comp (cubicRootScale a t ht) = x ↔ ∀ i, a i ≠ 0 → t i = 1 := by
  constructor
  · intro h i ha
    have hxi : x (cubicRoot a i) ≠ 0 := by
      intro hz
      exact ha ((cubicPoint_root_cube a x i).symm.trans (by rw [hz]; norm_num))
    have he := AlgHom.congr_fun h (cubicRoot a i)
    simp only [AlgHom.comp_apply, cubicRootScale_root, map_mul, AlgHom.commutes,
      Algebra.algebraMap_self_apply] at he
    exact mul_right_cancel₀ hxi (he.trans (one_mul _).symm)
  · intro h
    apply cubicRootHom_ext
    intro i
    simp only [AlgHom.comp_apply, cubicRootScale_root, map_mul, AlgHom.commutes,
      Algebra.algebraMap_self_apply]
    by_cases ha : a i = 0
    · have hx₀ : x (cubicRoot a i) = 0 := by
        by_contra hn
        exact pow_ne_zero 3 hn ((cubicPoint_root_cube a x i).trans ha)
      rw [hx₀, mul_zero]
    · rw [h i ha, one_mul]

private theorem primitiveCubePower_eq_one_iff {ξ : F} (hξ : IsPrimitiveRoot ξ 3) (a : ZMod 3) :
    ξ ^ a.val = 1 ↔ a = 0 := by
  constructor
  · intro h
    apply ZMod.val_injective
    have he : ξ ^ a.val = ξ ^ (0 : ZMod 3).val := by
      simpa only [ZMod.val_zero, pow_zero] using h
    exact hξ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) he
  · rintro rfl
    simp

universe u

set_option maxRecDepth 2048 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the actual character algebra of a field fiber, a deck element
fixes a point precisely when its relabeled weights are supported on
the vanishing branch values. -/
theorem branchAlgebraPoint_deck_fixed_iff {F : Type u} [Field F] (s : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) (u : Fˣ) (hu : s (π 3) = (u : F))
    {ξ : F} (hξ : IsPrimitiveRoot ξ 3) (g : CoverCharacter) (x : BranchAlgebra s →ₐ[F] F) :
    x.comp (branchAlgebraCharacterAction s hξ g) = x ↔
      ∀ i : Fin 3, s (π i.castSucc) ≠ 0 → branchDeckRelabel π g i = 0 := by
  let a := branchLocalRatio (s ∘ π) u
  let t (i : Fin 3) := ξ ^ (branchDeckRelabel π g i).val
  have ht (i : Fin 3) : t i ^ 3 = 1 := by
    change (ξ ^ (branchDeckRelabel π g i).val) ^ 3 = 1
    rw [← pow_mul, mul_comm (branchDeckRelabel π g i).val 3, pow_mul, hξ.pow_eq_one, one_pow]
  let E := branchMixedModelEquiv s π u hu
  let D := branchAlgebraCharacterAction s hξ g
  let T := cubicRootScale a t ht
  let y := x.comp E.symm.toAlgHom
  have hD : E.toAlgHom.comp (D.comp E.symm.toAlgHom) = T :=
    branchMixedModelDeck_eq s π u hu ξ hξ.pow_eq_one g D (fun b r => by
      rw [show D = branchAlgebraCharacterAction s hξ g from rfl, branchAlgebraCharacterAction_basis]
      simp only [Algebra.algebraMap_self_apply])
  have hAct (z : CubicRootAlgebra a) : E (D (E.symm z)) = T z := AlgHom.congr_fun hD z
  have hFixed : x.comp D = x ↔ y.comp T = y := by
    constructor
    · intro h
      apply AlgHom.ext
      intro z
      change x (E.symm (T z)) = x (E.symm z)
      rw [← hAct z, E.symm_apply_apply]
      exact AlgHom.congr_fun h (E.symm z)
    · intro h
      apply AlgHom.ext
      intro z
      have he := AlgHom.congr_fun h (E z)
      change x (E.symm (T (E z))) = x (E.symm (E z)) at he
      rw [← hAct] at he
      change x (D z) = x z
      simpa only [E.symm_apply_apply] using he
  have hNonzero (i : Fin 3) : a i ≠ 0 ↔ s (π i.castSucc) ≠ 0 := by
    change (↑(u⁻¹) : F) * s (π i.castSucc) ≠ 0 ↔ _
    exact ⟨fun h hz => h (by rw [hz, mul_zero]), mul_ne_zero (u⁻¹).ne_zero⟩
  rw [hFixed, cubicPoint_fixedByScale_iff a t ht y]
  simp only [t, primitiveCubePower_eq_one_iff hξ, hNonzero]

end

end Uniruledness.AbelianCover
