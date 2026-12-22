import Uniruledness.AbelianCover.DenseChartFundamentalGroupKernel
import Uniruledness.AbelianCover.ToricComplexAnalyticManifold
import Uniruledness.AbelianCover.ToricComplexBranchPuncturedNeighborhood

/-!
# Local loop generators of the toric branch complement
-/

namespace Uniruledness.AbelianCover

open Set

theorem toricComplexBranchComplement_inter_isPathConnected {U : Set toricComplexPoints}
    (hU : IsOpen U) (hPath : IsPathConnected U) : IsPathConnected (toricComplexBranchComplement ∩ U) := by
  apply isPathConnected_inter_of_dense_of_local_basis _ toricComplexBranchComplement_dense _ hU hPath
  intro q O hO hq
  obtain ⟨W, hW, hqW, hWO, _, hP⟩ := toricComplexPoint_has_simplyConnected_punctured_neighborhood_within q hO hq
  exact ⟨W, hW, hqW, hWO, hP⟩

/-- For any open cover of the toric base, the transports of loops in
its punctured open sets normally generate the branch complement group. -/
theorem toricComplexBranchComplement_local_loops_normally_generate
    {ι : Type*} (U : ι → Set toricComplexPoints) (hOpen : ∀ i, IsOpen (U i))
    (hCover : ∀ q : toricComplexPoints, ∃ i, q ∈ U i) (o : toricComplexBranchComplement) :
    Subgroup.normalClosure (denseChartBasedLoops toricComplexBranchComplement U o) = ⊤ := by
  letI := toricComplexAnalyticChartedSpace
  letI : LocallyPathConnectedSpace toricComplexPoints :=
    ChartedSpace.locallyPathConnectedSpace (H := Fin 3 → ℂ) (M := toricComplexPoints)
  letI := toricComplexPoints_simplyConnected
  letI : PathConnectedSpace toricComplexBranchComplement :=
    isPathConnected_iff_pathConnectedSpace.mp toricComplexBranchComplement_isOpen_isPathConnected.2
  let N := Subgroup.normalClosure (denseChartBasedLoops toricComplexBranchComplement U o)
  let χ := QuotientGroup.mk' N
  have hχ : χ = 1 := by
    apply fundamentalGroup_hom_eq_one_of_openCover_loops toricComplexBranchComplement_dense
      (fun _ => toricComplexBranchComplement_inter_isPathConnected) U hOpen hCover
    intro i a r q hq
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i, a, r, q, hq, rfl⟩)
  apply top_le_iff.mp
  intro g _
  exact (QuotientGroup.eq_one_iff _).mp (DFunLike.congr_fun hχ g)

end Uniruledness.AbelianCover
