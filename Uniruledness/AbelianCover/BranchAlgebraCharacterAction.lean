import Uniruledness.AbelianCover.BranchAlgebraGround
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The character scalings of the branch algebra
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

universe u

noncomputable section

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

/-- The scalar of a deck element in character coordinates. -/
def branchAlgebraCharacterWeight (ξ : K) (a g : CoverCharacter) : A :=
  algebraMap K A (ξ ^ (∑ i : Fin 3, a i * g i).val)

private theorem branchAlgebraCharacterWeight_add {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (a b g : CoverCharacter) :
    branchAlgebraCharacterWeight (A := A) ξ (a + b) g =
      branchAlgebraCharacterWeight ξ a g * branchAlgebraCharacterWeight ξ b g := by
  unfold branchAlgebraCharacterWeight
  rw [← map_mul]
  congr 1
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [ZMod.val_add, ← pow_add]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hξ.pow_eq_one

private def branchDeckLinear (s : Fin 4 → A) (ξ : K) (g : CoverCharacter) : BranchAlgebra s →ₗ[A] BranchAlgebra s :=
  (branchAlgebraCoordinates s).symm.toLinearMap.comp
    ((Finsupp.lsum A (fun a => branchAlgebraCharacterWeight (A := A) ξ a g • Finsupp.lsingle a)).comp
      (branchAlgebraCoordinates s).toLinearMap)

set_option backward.isDefEq.respectTransparency false in
private theorem branchDeckLinear_basis (s : Fin 4 → A) (ξ : K) (g a : CoverCharacter) (r : A) :
    branchDeckLinear s ξ g (branchBasis s a r) =
      branchBasis s a (branchAlgebraCharacterWeight (A := A) ξ a g * r) := by
  apply (branchAlgebraCoordinates s).injective
  change (branchAlgebraCoordinates s) ((branchAlgebraCoordinates s).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  change Finsupp.lsum A (fun a => branchAlgebraCharacterWeight (A := A) ξ a g • Finsupp.lsingle a)
      (Finsupp.single a r) = Finsupp.single a _
  rw [Finsupp.lsum_single]
  change branchAlgebraCharacterWeight (A := A) ξ a g • Finsupp.single a r = _
  rw [Finsupp.smul_single, smul_eq_mul]

set_option maxHeartbeats 5700000 in
set_option backward.isDefEq.respectTransparency false in
/-- A deck element acts on the entire branch algebra by scaling
each basis vector by its character. Carry factors are fixed. -/
def branchAlgebraCharacterAction (s : Fin 4 → A) {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (g : CoverCharacter) : BranchAlgebra s →ₐ[A] BranchAlgebra s := by
  let e := branchDeckLinear s ξ g
  have hZero : branchAlgebraCharacterWeight (A := A) ξ 0 g = 1 := by
    simp [branchAlgebraCharacterWeight]
  exact
    { toFun := e
      map_zero' := e.map_zero
      map_add' := e.map_add
      map_mul' := branchAlgebra_map_mul_of_basis s s e.toAddMonoidHom (fun a b r q => by
        change e (branchBasis s a r * branchBasis s b q) = e (branchBasis s a r) * e (branchBasis s b q)
        simp only [e, branchBasis_mul, branchDeckLinear_basis,
          branchAlgebraCharacterWeight_add hξ]
        apply congrArg (branchBasis s (a + b))
        ring)
      map_one' := by
        change e (branchBasis s 0 1) = branchBasis s 0 1
        rw [show e = branchDeckLinear s ξ g from rfl, branchDeckLinear_basis, hZero, one_mul]
      commutes' r := by
        change e (branchBasis s 0 r) = branchBasis s 0 r
        rw [show e = branchDeckLinear s ξ g from rfl, branchDeckLinear_basis, hZero, one_mul] }

theorem branchAlgebraCharacterAction_basis (s : Fin 4 → A) {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (g a : CoverCharacter) (r : A) :
    branchAlgebraCharacterAction s hξ g (branchBasis s a r) =
      branchBasis s a (algebraMap K A (ξ ^ (∑ i : Fin 3, a i * g i).val) * r) :=
  branchDeckLinear_basis s ξ g a r

end

end Uniruledness.AbelianCover
