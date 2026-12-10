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

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison on each affine intersection induces the expected
comparison for the normalization's character Čech group. -/
def normalizationCharacterLogCechHOneOfRanges {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (a : CoverCharacter)
    (hRange : ∀ J i (hi : i ∈ J),
      (normalizationCharacterCechRationalMap K hξ a J ⟨i, hi⟩).range =
        ((normalizationCommonCharacterCotangentMap K
          (hξ.map_of_injective (hBranchGroundFieldMap K).injective) a).comp
          (branchLogCechToField K (branchCharacterLogSupport a) (branchCharacterDivisor a) J i hi)).range) :
    ModulePresheafCechHOne (normalizationCotangentCharacterPresheaf K hξ a) (toricCechChartOpen K) ≃ₗ[K]
      BranchLogCechHOne K (branchCharacterLogSupport a) (branchCharacterDivisor a) := by
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  exact branchLogCechHOneEquivOfRanges K (normalizationCotangentCharacterPresheaf K hξ a)
    (toricCechChartOpen K) (branchCharacterLogSupport a) (branchCharacterDivisor a)
    (normalizationCharacterCechRationalMap K hξ a) (normalizationCommonCharacterCotangentMap K hζ a)
    (normalizationCharacterCechRationalMap_injective K hξ a)
    (normalizationCommonCharacterCotangentMap_injective K hζ a)
    (fun h hJ hT x => normalizationCharacterCechRationalMap_restrict K hξ a h hJ hT x)
    hRange

end

end Uniruledness.AbelianCover
