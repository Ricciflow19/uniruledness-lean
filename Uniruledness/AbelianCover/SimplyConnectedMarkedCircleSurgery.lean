import Uniruledness.AbelianCover.FramedCircleFamilyExteriorFundamentalGroup
import Uniruledness.AbelianCover.FramedCircleFamilyOverlapTopology
import Uniruledness.AbelianCover.OpenOverlapFundamentalGroup

/-! A single marked framed circle surgery on a simply connected
source preserves simple connectivity. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M Y : Type} [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M]
  [LocallyPathConnectedSpace M] [TopologicalSpace Y] {n : ℕ}
  [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]

local instance markedCircleNormalDimension : Fact (Module.finrank ℝ (Euc (n + 1)) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

set_option maxHeartbeats 6000000 in
/-- A single circle surgery of normal codimension at least three
preserves simple connectivity on the exact marked final manifold. -/
theorem FramedCircleFamilySurgeryCover.simplyConnected_of_single_circle_surgery
    (hn : 2 ≤ n) (q₀ : sphere (0 : Euc (n + 1)) 1)
    (T : FramedInteriorCircleTube (J n) M (n + 1)) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < T.radius)
    (ρ : M → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (T.tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = T.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (hOff : EqOn ρ (fun _ => b) T.tube.targetᶜ)
    (S : FramedCircleFamilySurgeryCover (fun _ : Unit => T) a b
      (circleFamilySurgeryExterior a (fun _ : Unit => hρ)) Y) :
    SimplyConnectedSpace Y := by
  let U := circleFamilySurgeryExterior a (fun _ : Unit => hρ)
  let := circleSurgeryCapEuclideanChartedSpace n b
  have hDisj : Pairwise (fun i j : Unit => Disjoint T.tube.target T.tube.target) :=
    fun i j h => (h (Subsingleton.elim i j)).elim
  obtain ⟨hPath, hBij⟩ := framedCircleFamilyExterior_fundamentalGroup_bijective hn q₀ (fun _ : Unit => T)
    hDisj ha hab (fun _ => hb) (fun _ => ρ) (fun _ => hρ) (fun _ => hRadius)
    (fun _ => hBelow) (fun _ => hOff)
  have hSC : SimplyConnectedSpace U := by
    refine simply_connected_iff_loops_nullhomotopic.mpr ⟨hPath, fun o p => ?_⟩
    let j : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := (hBij o).injective (Subsingleton.elim
      (FundamentalGroup.map j o (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))
      (FundamentalGroup.map j o 1))
    exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath he)
  let := hSC
  let : SimplyConnectedSpace (circleSurgeryCap n b) :=
    framedSurgeryCap_simplyConnected (by omega : 1 < n) q₀ (ha.trans hab)
  have hEmb : IsOpenEmbedding S.exterior := (isOpenEmbedding_iff_continuous_injective_isOpenMap).mpr
    ⟨S.exterior_local.contMDiff.continuous, S.exterior_injective, S.exterior_local.isOpenMap⟩
  have hCap : IsOpenEmbedding (S.cap ()) := (isOpenEmbedding_iff_continuous_injective_isOpenMap).mpr
    ⟨(S.cap_local ()).contMDiff.continuous, S.cap_injective (), (S.cap_local ()).isOpenMap⟩
  let A : Bool → Set Y := fun i => if i then range (S.cap ()) else range S.exterior
  have hI : IsPathConnected (A false ∩ A true) :=
    S.overlap_isPathConnected hn ha hab (fun _ => hb) hDisj (fun _ => hRadius) (fun _ => hOff) ()
  have hS (i : Bool) : IsSimplyConnected (A i) := by
    cases i
    · exact hEmb.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
    · exact hCap.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨o, ho⟩ := hI.nonempty
  refine simplyConnectedSpace_of_commonPoint_chartCover A ?_ ?_ hS ?_ o ?_
  · intro i
    cases i
    · exact hEmb.isOpen_range
    · exact hCap.isOpen_range
  · intro y
    rcases S.cover y with h | h
    · exact ⟨false, h⟩
    · obtain ⟨j, h⟩ := mem_iUnion.mp h
      cases j
      exact ⟨true, h⟩
  · intro i j
    cases i <;> cases j
    · rw [inter_self]
      exact (hS false).isPathConnected
    · exact hI
    · rwa [inter_comm]
    · rw [inter_self]
      exact (hS true).isPathConnected
  · intro i
    cases i
    · exact ho.1
    · exact ho.2

end

end Uniruledness.AbelianCover
