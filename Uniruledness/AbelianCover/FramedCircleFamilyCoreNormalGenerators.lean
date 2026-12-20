import Uniruledness.AbelianCover.FramedCircleFamilyOverlapTopology
import Uniruledness.AbelianCover.FramedCircleFamilyExteriorFundamentalGroup
import Uniruledness.AbelianCover.FramedCircleTubeNormalGenerator
import Uniruledness.AbelianCover.DisjointSimplyConnectedCapsFundamentalGroupKernel

/-! If a family of framed circle surgeries produces a simply
connected manifold, its actual core circles normally generate
the original fundamental group. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace Path.Homotopic.Quotient
open scoped Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M Y ι : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace Y]
  [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] {n : ℕ}
  [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]
  {A : ι → FramedInteriorCircleTube (J n) M (n + 1)}
  {a b : ℝ} {ρ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)}

local instance normalSphereDimension : Fact (Module.finrank ℝ (Euc (n + 1)) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

namespace FramedCircleFamilySurgeryCover

set_option maxHeartbeats 9500000 in
set_option synthInstance.maxHeartbeats 500000 in
/-- The actual geometric family of attaching circles normally
generates, at any original basepoint and with any reference paths,
if the simultaneous surgery result is simply connected. -/
theorem normalClosure_cores_eq_top [SimplyConnectedSpace Y]
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hn : 2 ≤ n) (q₀ : sphere (0 : Euc (n + 1)) 1) (ha : 0 < a) (hab : a < b)
    (hRad : ∀ i, b < (A i).radius)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hBelow : ∀ i, ρ i ⁻¹' Iio b = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ)
    (o : M) (r : ∀ i, Path o ((A i).core 1)) :
    Subgroup.normalClosure (range (fun i => transportedLoop (r i)
      (fundamentalCircleLoop.map (A i).core.continuous))) = ⊤ := by
  let U := circleFamilySurgeryExterior a hρ
  let N := Subgroup.normalClosure (range (fun i => transportedLoop (r i)
    (fundamentalCircleLoop.map (A i).core.continuous)))
  let := circleSurgeryCapEuclideanChartedSpace n b
  have hEmb : IsOpenEmbedding S.exterior := (isOpenEmbedding_iff_continuous_injective_isOpenMap).mpr
    ⟨S.exterior_local.contMDiff.continuous, S.exterior_injective, S.exterior_local.isOpenMap⟩
  have hCap (i : ι) : IsOpenEmbedding (S.cap i) := (isOpenEmbedding_iff_continuous_injective_isOpenMap).mpr
    ⟨(S.cap_local i).contMDiff.continuous, S.cap_injective i, (S.cap_local i).isOpenMap⟩
  obtain ⟨hPath, hBij⟩ := framedCircleFamilyExterior_fundamentalGroup_bijective hn q₀ A hDisj
    ha hab hRad ρ hρ hRadius hBelow hOff
  let : PathConnectedSpace U := hPath
  let Z := range S.exterior
  let V (i : ι) := range (S.cap i)
  let D : U ≃ₜ Z := hEmb.isEmbedding.toHomeomorph
  let : PathConnectedSpace Z := D.pathConnectedSpace
  let hConn (i : ι) := S.overlap_isPathConnected hn ha hab hRad hDisj hRadius hOff i
  let : SimplyConnectedSpace (circleSurgeryCap n b) := framedSurgeryCap_simplyConnected (by omega : 1 < n) q₀ (ha.trans hab)
  have hSC (i : ι) : IsSimplyConnected (V i) :=
    (hCap i).isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have hCover : Z ∪ ⋃ i, V i = univ := eq_univ_of_forall S.cover
  let z : Z := Classical.choice inferInstance
  let F : C(Z, U) := ⟨D.symm, D.symm.continuous⟩
  let G : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let f := G.comp F
  let e := PathConnectedSpace.somePath o (f z)
  let L := (FundamentalGroup.fundamentalGroupMulEquivOfPath e.symm).toMonoidHom.comp (FundamentalGroup.map f z)
  have hL : Surjective L := by
    apply Function.Surjective.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath e.symm).surjective
    rw [fundamentalGroup_map_comp']
    exact (hBij (D.symm z)).surjective.comp (fundamentalGroupHomeomorphEquiv D.symm z).surjective
  have hK := fundamentalGroup_map_ker_eq_normalClosure_of_disjoint_simplyConnected_caps V
    hEmb.isOpen_range (fun i => (hCap i).isOpen_range) hCover
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance) hConn S.disjoint_caps hSC z
  have hTop : Subgroup.normalClosure (denseChartBasedLoops Z V z) = ⊤ := by
    rw [← hK]
    ext x
    exact ⟨fun _ => Subgroup.mem_top _, fun _ => Subsingleton.elim _ _⟩
  have hLe : Subgroup.normalClosure (denseChartBasedLoops Z V z) ≤ N.comap L := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, w, s, p, hp, rfl⟩
    have hTube (t : unitInterval) : f (p t) ∈ (A i).tube.target := by
      apply S.exterior_mem_tube_target_of_cap ha hRad i (D.symm (p t))
      have he : S.exterior (D.symm (p t)) = (p t).val := congrArg Subtype.val (D.apply_symm_apply (p t))
      rw [he]
      exact hp t
    have hNormal : transportedLoop (e.trans (s.map f.continuous)) (p.map f.continuous) ∈ N :=
      transportedLoop_mem_normal_of_framedCircleTube (A i) N (r i)
        (Subgroup.subset_normalClosure (mem_range_self i)) _ _ hTube
    change L (transportedLoop s p) ∈ N
    have hMap : L (transportedLoop s p) = transportedLoop (e.trans (s.map f.continuous))
        (p.map f.continuous) := by
      change FundamentalGroup.fundamentalGroupMulEquivOfPath e.symm
        (FundamentalGroup.map f z (transportedLoop s p)) = _
      rw [fundamentalGroup_map_transportedLoop]
      unfold transportedLoop
      rw [fundamentalGroup_conjugate_fromPath]
      simp only [mk_trans, mk_symm, pathQuotient_symm_of_trans, trans_assoc]
    rw [hMap]
    exact hNormal
  apply top_unique
  intro g _
  obtain ⟨v, rfl⟩ := hL g
  exact hLe (hTop.symm ▸ Subgroup.mem_top v)

end FramedCircleFamilySurgeryCover

end

end Uniruledness.AbelianCover
