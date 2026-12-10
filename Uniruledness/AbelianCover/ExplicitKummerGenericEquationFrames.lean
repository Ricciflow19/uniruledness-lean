import Uniruledness.AbelianCover.ExplicitKummerGenericDeckAction

/-!
# Read the fixed generic character frame in any presentation of its equations
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance genericEquationFrameIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev F := (toricScheme K).functionField
private abbrev L := KummerField (hBranchRatio K)

variable [CharZero (F K)]

/-- Read the fixed generic frame using the common character
coordinates. The equality of equations identifies their multiplication
laws. -/
def hBranchGenericFiberAtEquations (i : MaximalChart) (s : Fin 4 → F K)
    (hs : s = hBranchFunctionFieldValue K i) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    BranchAlgebra s ≃ₐ[F K] L K where
  toFun x := hBranchGenericFiberEquiv K i hζ x
  invFun y := (hBranchGenericFiberEquiv K i hζ).symm y
  left_inv := (hBranchGenericFiberEquiv K i hζ).symm_apply_apply
  right_inv := (hBranchGenericFiberEquiv K i hζ).apply_symm_apply
  map_mul' := by
    subst s
    exact (hBranchGenericFiberEquiv K i hζ).map_mul
  map_add' := by
    subst s
    exact (hBranchGenericFiberEquiv K i hζ).map_add
  commutes' := by
    subst s
    exact (hBranchGenericFiberEquiv K i hζ).commutes

theorem hBranchGenericFiberAtEquations_apply (i : MaximalChart) (s : Fin 4 → F K)
    (hs : s = hBranchFunctionFieldValue K i) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    (x : BranchAlgebra s) :
    hBranchGenericFiberAtEquations K i s hs hζ x = hBranchGenericFiberEquiv K i hζ x :=
  rfl

set_option maxHeartbeats 4100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The same explicit deck weights hold in every presentation of
the generic branch equations in a fixed chart frame. -/
theorem hBranchGenericFiberAtEquations_deck_basis (i : MaximalChart) (s : Fin 4 → F K)
    (hs : s = hBranchFunctionFieldValue K i) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    (g a : CoverCharacter) (r : F K) :
    let x := hBranchGenericFiberAtEquations K i s hs hζ (branchBasis s a r)
    ((hBranchKummerGaloisEquiv K hζ).symm g).toMul x =
      algebraMap (F K) (L K) (ζ ^ (∑ j : Fin 3, a j * g j).val) * x := by
  subst s
  exact hBranchGenericFiberEquiv_deck_basis K i hζ g a r

set_option backward.isDefEq.respectTransparency false in
theorem hBranchGenericFiberAtEquations_basis_one (i : MaximalChart) (s : Fin 4 → F K)
    (hs : s = hBranchFunctionFieldValue K i) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    (a : CoverCharacter) :
    hBranchGenericFiberAtEquations K i s hs hζ (branchBasis s a 1) =
      hBranchGenericFiberEquiv K i hζ (branchBasis (hBranchFunctionFieldValue K i) a 1) :=
  rfl

end

end Uniruledness.AbelianCover
