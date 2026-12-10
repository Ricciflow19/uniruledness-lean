import Uniruledness.AbelianCover.NormalizationFieldGroundComparison
import Uniruledness.AbelianCover.ExplicitKummerRationalCotangentCommonFrame
import Uniruledness.AbelianCover.RationalCotangentEigenLinearEquiv

/-!
# The common character frame with the actual normalization ground map
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance commonActualBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField
private abbrev L := KummerField (hBranchRatio K)
private abbrev f := toricStructureMap K

local instance commonActualBaseAlgebra : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (F K)]

local instance commonActualCoverAlgebra : Algebra K (L K) :=
  normalizationFieldGroundAlgebra K (X K) (L K) (f K)

local instance (priority := 10000) : SMul K (L K) :=
  (commonActualCoverAlgebra K).toSMul

local instance (priority := 10000) : SMul (F K) (L K) :=
  (inferInstance : Algebra (F K) (L K)).toSMul

local instance commonActualCoverTower : IsScalarTower K (F K) (L K) :=
  IsScalarTower.of_algebraMap_eq' (R := K) (S := F K) (A := L K)
    (normalizationFieldGroundHom_explicitKummer K)

/-- Multiply the pulled back rational form by the character function
in chart zero, using the ground structure of the actual cover. -/
def normalizationCommonCharacterCotangentMap {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    (a : CoverCharacter) : Ω[F K⁄K] →ₗ[K] Ω[L K⁄K] :=
  hBranchGenericCharacterFunction K 0 hζ a • (KaehlerDifferential.map K K (F K) (L K)).restrictScalars K

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationCommonCharacterCotangentMap_injective {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    (a : CoverCharacter) : Function.Injective (normalizationCommonCharacterCotangentMap K hζ a) := by
  letI : IsGalois (F K) (L K) := ⟨⟩
  intro x y h
  apply rationalCotangentPullback_injective (L := L K) (toricFunctionFieldCotangentBasis K 0)
  apply smul_right_injective Ω[L K⁄K] (hBranchGenericCharacterFunction_ne_zero K 0 hζ a)
  exact h

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Passing from a chart frame to the common frame leaves the rational
image in the cover unchanged. -/
theorem normalizationCommonCharacterCotangentMap_frame {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    (a : CoverCharacter) (i : MaximalChart) (x : Ω[F K⁄K]) :
    normalizationCommonCharacterCotangentMap K hζ a
      ((toricFunctionFieldCartierFrame K (branchCharacterDivisor a) i : F K) • x) =
      hBranchGenericCharacterFunction K i hζ a • KaehlerDifferential.map K K (F K) (L K) x := by
  let p := KaehlerDifferential.map K K (F K) (L K)
  let t := (toricFunctionFieldCartierFrame K (branchCharacterDivisor a) i : F K)
  let y := hBranchGenericCharacterFunction K 0 hζ a
  change y • p (t • x) = _
  have ht : hBranchGenericCharacterFunction K i hζ a = algebraMap (F K) (L K) t * y := by
    rw [show t = ((toricFunctionFieldCartierFrame K (branchCharacterDivisor a) i : F K)) from rfl,
      toricFunctionFieldCartierFrame_eq_transition]
    exact hBranchGenericCharacterFunction_reframe K a 0 i hζ
  rw [map_smul, ht, mul_smul, IsScalarTower.algebraMap_smul (L K)]
  exact smul_comm y t (p x)

end

end Uniruledness.AbelianCover
