import Uniruledness.AbelianCover.BranchGenericCotangentDeckAction
import Uniruledness.AbelianCover.SplitBranchDeckAction

/-!
# Deck transformations have no fixed lift over a unit branch evaluation
-/

namespace Uniruledness.AbelianCover

universe u

noncomputable section

variable {K A B : Type u} [Field K] [CommRing A] [CommRing B] [Nontrivial B]
variable [Algebra K A] [Algebra K B]

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- An evaluation at which the four branch constants are one cannot
be fixed by a nontrivial deck transformation. -/
theorem branchEvaluation_characterAction_fixed_eq_zero (s : Fin 4 → A)
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (g : CoverCharacter)
    (q : BranchAlgebra s →ₐ[K] B)
    (hBranch : ∀ i, q (algebraMap A (BranchAlgebra s) (s i)) = 1)
    (hFix : ∀ x, q (branchAlgebraCharacterAction s hξ g x) = q x) :
    g = 0 := by
  funext i
  let x := branchBasis s (branchCoordinateCharacter i) 1
  let y := q x
  let t := ξ ^ (g i).val
  have hCube : y ^ 3 = 1 := by
    have h := congrArg q (branchCoordinateBasis_cube s i)
    simpa only [x, y, map_pow, map_mul, hBranch, one_pow, mul_one] using h
  have hAct : branchAlgebraCharacterAction s hξ g x = algebraMap K A t • x := by
    simpa only [branchRadical, inv_one, Units.val_one] using
      branchAlgebraCharacterAction_radical s (1 : Aˣ) hξ g i
  have hScalar : algebraMap K B t * y = y := by
    have h := hFix x
    have hSmul : algebraMap K A t • x = t • x :=
      IsScalarTower.algebraMap_smul A t x
    rw [hAct, hSmul, map_smul] at h
    exact (Algebra.smul_def t y).symm.trans h
  have hT : algebraMap K B t = 1 := calc
    _ = algebraMap K B t * y ^ 3 := by rw [hCube, mul_one]
    _ = (algebraMap K B t * y) * y ^ 2 := by ring
    _ = y ^ 3 := by rw [hScalar]; ring
    _ = 1 := hCube
  have hRoot : t = 1 := (algebraMap K B).injective (hT.trans (map_one _).symm)
  obtain ⟨n, hn⟩ := hξ.dvd_of_pow_eq_one (g i).val hRoot
  have hLt := ZMod.val_lt (g i)
  apply ZMod.val_injective
  simp only [Pi.zero_apply, ZMod.val_zero]
  omega

end

end Uniruledness.AbelianCover
