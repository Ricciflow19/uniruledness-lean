import Uniruledness.AbelianCover.NormalizationCotangentCechDimensionReduction
import Uniruledness.AbelianCover.NormalizationCharacterLogCechComparison

/-!
# The ordinary cotangent Čech dimension of the explicit normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationLogComparisonIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

/-- The ordinary relative cotangent Čech group of the explicit
normalization on its eight affine preimage charts has dimension 29. -/
theorem normalizationPreimageCotangentCechHOne_finrank {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    Module.finrank K (NormalizationPreimageCotangentCechHOne K) = 29 :=
  normalizationPreimageCotangentCechHOne_finrank_of_log K hξ
    (normalizationCharacterLogCechHOneEquiv K hξ)

end

end Uniruledness.AbelianCover
