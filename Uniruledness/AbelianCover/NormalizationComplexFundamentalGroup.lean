import Uniruledness.AbelianCover.NormalizationComplexUnramifiedConnected
import Uniruledness.AbelianCover.SimplyConnectedChartCover

/-!
# The fundamental group inclusion from the branch complement
-/

namespace Uniruledness.AbelianCover

open Set

private abbrev D := normalizationComplexProjection ⁻¹' toricComplexBranchComplement

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
/-- Every loop in the normalization based away from the branch locus
can be represented by a loop entirely away from that locus. -/
theorem normalizationComplexUnramified_inclusion_fundamentalGroup_surjective (x : D) :
    Function.Surjective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(D, normalizationComplexPoints)) x) := by
  letI := normalizationComplexPoints_locallyPathConnectedSpace
  choose U hOpen hMem hSimply hLocal using normalizationComplexPoint_has_simplyConnected_cubic_neighborhood
  intro p
  obtain ⟨q, hq⟩ := pathQuotient_map_surjective_of_dense_chartCover D normalizationComplexUnramified_dense
    U hOpen (fun y => ⟨y, hMem y⟩) hSimply hLocal (FundamentalGroup.toPath p)
  exact ⟨FundamentalGroup.fromPath q, congrArg FundamentalGroup.fromPath hq⟩

end Uniruledness.AbelianCover
