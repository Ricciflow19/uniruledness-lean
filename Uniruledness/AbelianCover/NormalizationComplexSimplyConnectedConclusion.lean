import Uniruledness.AbelianCover.NormalizationComplexSimplyConnected
import Uniruledness.AbelianCover.ToricBranchGlobalMeridiansCommute

/-!
# Simple connectedness of the explicit branched normalization
-/

namespace Uniruledness.AbelianCover

/-- The ordinary complex points of the explicit normalization form a
simply connected space. -/
theorem normalizationComplexPoints_simplyConnected : SimplyConnectedSpace normalizationComplexPoints :=
  normalizationComplexPoints_simplyConnected_of_global_commutation toricBranchGlobalFundamentalGroup_commute

end Uniruledness.AbelianCover
