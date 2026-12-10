import Uniruledness.AbelianCover.CotangentCechPreimageComparison
import Uniruledness.AbelianCover.NormalizationCharacterLogCechComparison
import Uniruledness.AbelianCover.NormalizationCotangentCharacterDecomposition

/-!
# Reduction of the normalization cotangent dimension to the log-character comparison
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationLogComparisonIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

/-- First Čech cohomology of the actual section-ring differentials on
the finite preimage cover of the normalization. -/
abbrev NormalizationPreimageCotangentCechHOne :=
  let n := toricKummerCoverMap K (hBranchRatio K)
  ModulePresheafCechHOne (schemeCotangentPresheaf K (n ≫ toricStructureMap K))
    (fun i => n ⁻¹ᵁ toricCechChartOpen K i)

set_option maxHeartbeats 6900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The base-indexed and preimage-indexed cotangent Čech complexes
compute the same first cohomology. -/
def normalizationPreimageCotangentCechHOneEquiv :
    ModulePresheafCechHOne (normalizationCotangentPresheafOnBase K) (toricCechChartOpen K) ≃ₗ[K]
      NormalizationPreimageCotangentCechHOne K := by
  let n := toricKummerCoverMap K (hBranchRatio K)
  let P := schemeCotangentPresheaf K (n ≫ toricStructureMap K)
  let Q := (TopologicalSpace.Opens.map n.base).op ⋙ P
  let U := toricCechChartOpen K
  let V (i : MaximalChart) := n ⁻¹ᵁ U i
  exact cechHOneEquivOfChain (modulePresheafCechDifferentialZero Q U) (modulePresheafCechDifferentialOne Q U)
    (modulePresheafCechDifferentialZero P V) (modulePresheafCechDifferentialOne P V)
    (modulePresheafCech_square Q U) (modulePresheafCech_square P V)
    (cechPreimageEquivZero n P U) (cechPreimageEquivOne n P U) (cechPreimageEquivTwo n P U)
    (cechPreimageEquiv_comm_zero n P U) (cechPreimageEquiv_comm_one n P U)

set_option maxHeartbeats 6200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Once the comparison with the logarithmic complex is made in each
actual character, the dimension of the normalization cotangent Čech
group is the sum of the 27 logarithmic character dimensions. -/
theorem normalizationPreimageCotangentCechHOne_finrank_of_log {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (compare : ∀ a : CoverCharacter,
      ModulePresheafCechHOne (normalizationCotangentCharacterPresheaf K hξ a) (toricCechChartOpen K) ≃ₗ[K]
        BranchLogCechHOne K (branchCharacterLogSupport a) (branchCharacterDivisor a)) :
    Module.finrank K (NormalizationPreimageCotangentCechHOne K) = 29 := by
  let e := (normalizationPreimageCotangentCechHOneEquiv K).symm.trans
    ((normalizationCotangentCechHOneCharacterDecomposition K hξ).trans (LinearEquiv.piCongrRight compare))
  exact e.finrank_eq.trans (branchCharacterLogCechHOne_total_finrank K)

/-- The ordinary relative cotangent Čech group of the explicit
normalization on its eight affine preimage charts has dimension 29. -/
theorem normalizationPreimageCotangentCechHOne_finrank {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    Module.finrank K (NormalizationPreimageCotangentCechHOne K) = 29 :=
  normalizationPreimageCotangentCechHOne_finrank_of_log K hξ
    (normalizationCharacterLogCechHOneEquiv K hξ)

end

end Uniruledness.AbelianCover
