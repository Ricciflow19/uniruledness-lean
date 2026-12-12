import Uniruledness.AbelianCover.DenseChartFundamentalGroupKernel
import Uniruledness.AbelianCover.NormalizationComplexFundamentalGroup

/-!
# The local relations in the ordinary fundamental group of the normalization
-/

namespace Uniruledness.AbelianCover

open Set

noncomputable section

private abbrev D := normalizationComplexProjection ⁻¹' toricComplexBranchComplement

/-- Filling in the branch locus kills precisely the normal closure of
the local loops in the unramified parts of the chosen cubic neighborhoods. -/
theorem normalizationComplexUnramified_inclusion_ker_eq_normalClosure
    {ι : Type*} (U : ι → Set normalizationComplexPoints) (hOpen : ∀ i, IsOpen (U i))
    (hCover : ∀ q : normalizationComplexPoints, ∃ i, q ∈ U i) (hChart : ∀ i, IsSimplyConnected (U i))
    (o : D) :
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(D, normalizationComplexPoints)) o).ker =
      Subgroup.normalClosure (denseChartBasedLoops D U o) := by
  letI := normalizationComplexPoints_locallyPathConnectedSpace
  letI : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp
    normalizationComplexUnramified_isPathConnected
  exact fundamentalGroup_map_ker_eq_normalClosure_of_dense_openCover normalizationComplexUnramified_dense
    (fun _ => normalizationComplexUnramified_inter_isPathConnected) U hOpen hCover hChart o

/-- The whole normalization's fundamental group is the quotient by
these local loop relations. -/
def normalizationComplexFundamentalGroup_quotientLocalLoops
    {ι : Type*} (U : ι → Set normalizationComplexPoints) (hOpen : ∀ i, IsOpen (U i))
    (hCover : ∀ q : normalizationComplexPoints, ∃ i, q ∈ U i) (hChart : ∀ i, IsSimplyConnected (U i))
    (o : D) :
    FundamentalGroup D o ⧸ Subgroup.normalClosure (denseChartBasedLoops D U o) ≃*
      FundamentalGroup normalizationComplexPoints o.val := by
  let f := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(D, normalizationComplexPoints)) o
  have h : f.ker = Subgroup.normalClosure (denseChartBasedLoops D U o) :=
    normalizationComplexUnramified_inclusion_ker_eq_normalClosure U hOpen hCover hChart o
  exact (QuotientGroup.quotientMulEquivOfEq h.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f (normalizationComplexUnramified_inclusion_fundamentalGroup_surjective o))

end

end Uniruledness.AbelianCover
