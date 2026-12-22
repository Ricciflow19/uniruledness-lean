import Uniruledness.AbelianCover.BranchLogCechComparisonFromRanges
import Uniruledness.AbelianCover.ExplicitBranchCharacterLogCechHOne
import Uniruledness.AbelianCover.NormalizationCharacterCechRationalMap
import Uniruledness.AbelianCover.NormalizationCommonCharacterCotangentMap

/-!
# From local character lattices to the normalization's Čech groups
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance characterRangeIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev F := (toricScheme K).functionField
private abbrev L := KummerField (hBranchRatio K)

local instance characterRangeBaseAlgebra : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (toricScheme K).functionField]

local instance characterRangeCoverAlgebra : Algebra K (L K) :=
  normalizationFieldGroundAlgebra K (toricScheme K) (L K) (toricStructureMap K)

local instance (priority := 10000) characterRangeGroundSMul : SMul K (L K) :=
  (characterRangeCoverAlgebra K).toSMul

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison on each affine intersection induces the expected
comparison for the normalization's character Čech group. -/
def normalizationCharacterLogCechHZeroOneOfRanges {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (a : CoverCharacter)
    (hRange : ∀ J i (hi : i ∈ J),
      (normalizationCharacterCechRationalMap K hξ a J ⟨i, hi⟩).range =
        ((normalizationCommonCharacterCotangentMap K
          (hξ.map_of_injective (hBranchGroundFieldMap K).injective) a).comp
          (branchLogCechToField K (branchCharacterLogSupport a) (branchCharacterDivisor a) J i hi)).range) :
    ((modulePresheafCechDifferentialZero (normalizationCotangentCharacterPresheaf K hξ a)
        (toricCechChartOpen K)).ker ≃ₗ[K]
      (branchLogCechDZero K (branchCharacterLogSupport a) (branchCharacterDivisor a)).ker) ×
    (ModulePresheafCechHOne (normalizationCotangentCharacterPresheaf K hξ a) (toricCechChartOpen K) ≃ₗ[K]
      BranchLogCechHOne K (branchCharacterLogSupport a) (branchCharacterDivisor a)) := by
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  exact branchLogCechHZeroOneEquivOfRanges K (normalizationCotangentCharacterPresheaf K hξ a)
    (toricCechChartOpen K) (branchCharacterLogSupport a) (branchCharacterDivisor a)
    (normalizationCharacterCechRationalMap K hξ a) (normalizationCommonCharacterCotangentMap K hζ a)
    (normalizationCharacterCechRationalMap_injective K hξ a)
    (normalizationCommonCharacterCotangentMap_injective K hζ a)
    (fun h hJ hT x => normalizationCharacterCechRationalMap_restrict K hξ a h hJ hT x)
    hRange

/-- The character comparison on first cohomology. -/
def normalizationCharacterLogCechHOneOfRanges {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (a : CoverCharacter)
    (hRange : ∀ J i (hi : i ∈ J),
      (normalizationCharacterCechRationalMap K hξ a J ⟨i, hi⟩).range =
        ((normalizationCommonCharacterCotangentMap K
          (hξ.map_of_injective (hBranchGroundFieldMap K).injective) a).comp
          (branchLogCechToField K (branchCharacterLogSupport a) (branchCharacterDivisor a) J i hi)).range) :
    ModulePresheafCechHOne (normalizationCotangentCharacterPresheaf K hξ a) (toricCechChartOpen K) ≃ₗ[K]
      BranchLogCechHOne K (branchCharacterLogSupport a) (branchCharacterDivisor a) :=
  (normalizationCharacterLogCechHZeroOneOfRanges K hξ a hRange).2

end

end Uniruledness.AbelianCover
