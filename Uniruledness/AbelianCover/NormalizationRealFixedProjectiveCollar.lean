import Uniruledness.AbelianCover.NormalizationRealFixedProjectiveCollarMap
import Uniruledness.AbelianCover.ProjectiveTangentCollarModel
import Uniruledness.AbelianCover.SmoothMarkedBoundaryCollar

/-!
# A genuine smooth collar of the oriented projectivized tangent filling
-/

namespace Uniruledness.AbelianCover

open Bundle Function Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev W := NormalizationRealFixedFilling
private abbrev U := Fin 3 → ℝ
private abbrev H4 := EuclideanHalfSpace (3+1)
private abbrev I4 := 𝓡∂ (3+1)
private abbrev H := EuclideanHalfSpace 7
private abbrev I := 𝓡∂ 7
private abbrev J := 𝓘(ℝ,U × U)
private abbrev I₁ := 𝓡∂ 1
private abbrev N := NormalizationRealNormalProjectiveBundle
private abbrev Y := NormalizationRealCollaredProjectiveTangent
private abbrev T := normalizationRealFixedFillingCollarInterval
private abbrev t₀ := normalizationRealFixedFillingCollarZero
private abbrev L := realHalfSpaceConsLinearEquiv 3
private abbrev fc (p : F) := (normalizationRealReflectionChart p).fixedChart
private abbrev idx := normalizationRealFixedProjectiveCollarIndex
private abbrev base := normalizationRealFixedFillingCollarBase
private abbrev f := normalizationRealFixedProjectiveCollarMap

local instance projectiveCollarAmbientCharts : ChartedSpace H4 W := normalizationRealFixedFillingExpandedChartedSpace
local instance projectiveCollarAmbientSmooth : IsManifold I4 ∞ W := normalizationRealFixedFillingExpanded_isManifold
local instance projectiveCollarNormalCharts : ChartedSpace (U × U) N := normalizationRealNormalProjectiveChartedSpace
local instance projectiveCollarNormalSmooth : IsManifold J ∞ N := normalizationRealNormalProjective_isManifold

/-- Natural smooth seven-dimensional atlas of the tangent projectivization
in the expanded base atlas containing the marked collar charts. -/
@[instance_reducible]
def normalizationRealCollaredProjectiveTangentChartedSpace : ChartedSpace H Y :=
  projectivizedFourTangentChartedSpace W

local instance projectiveCollarTotalCharts : ChartedSpace H Y :=
  normalizationRealCollaredProjectiveTangentChartedSpace
local instance projectiveCollarTotalSmooth : IsManifold I ∞ Y :=
  projectivizedFourTangent_isManifold W

private abbrev Z := normalizationRealNormalProjectiveCore
private abbrev C := projectivizedFourTangentCore W

/-- In the actual projective charts of the two bundles the collar
parametrization is precisely the product map of the base, fiber,
and inward time coordinates. -/
theorem normalizationRealFixedProjectiveCollarMap_chart (p : F) (i : Fin 4) (z : N × T)
    (hz : z.1 ∈ (normalizationRealNormalProjectiveChart p i).source) :
    f z ∈ (projectivizedFourTangentChart W (idx p) i).source ∧
      I (projectivizedFourTangentChart W (idx p) i (f z)) =
        projectiveTangentCollarLinearEquiv (z.2.val.val 0,normalizationRealNormalProjectiveChart p i z.1) := by
  obtain ⟨hBase,hFiber⟩ := (normalizationRealNormalProjectiveChart_source p i z.1).mp hz
  have hPr := (normalizationRealFixedProjectiveCollarMap_data z).1
  have hFib := normalizationRealFixedProjectiveCollarMap_trivialization z p hBase
  have hfBase : (f z).proj ∈ (idx p).val.source := by
    change (normalizationRealFixedProjectiveCollarMap z).proj ∈ _
    rw [hPr]
    exact (normalizationRealFixedFillingCollarChart_source p _).mpr ⟨z.1.proj,z.2,hBase,rfl⟩
  refine ⟨(projectivizedFourTangentChart_source_iff W (idx p) i (f z)).mpr
    ⟨hfBase,hFib.symm ▸ hFiber⟩,?_⟩
  rw [projectivizedFourTangentChart_model_apply]
  change projectiveTangentHalfModelLinearEquiv
    (I4 ((idx p).val (normalizationRealFixedProjectiveCollarMap z).proj),
      realProjectiveThreeChart i (C.localTriv (idx p) (normalizationRealFixedProjectiveCollarMap z)).2) = _
  rw [hPr,hFib]
  change projectiveTangentHalfModelLinearEquiv
    (I4 (normalizationRealFixedFillingCollarChart p (normalizationRealFixedFillingCollarBase (z.1.proj,z.2))),
      realProjectiveThreeChart i (Z.localTriv p z.1).2) = _
  rw [normalizationRealFixedFillingCollarChart_apply,normalizationRealNormalProjectiveChart_apply p i z.1 hz,
    projectiveTangentCollarLinearEquiv_apply]

set_option maxHeartbeats 7500000 in
/-- The actual fiberwise collar parametrization is a local diffeomorphism
at every positive or zero collar time. -/
theorem normalizationRealFixedProjectiveCollarMap_isLocalDiffeomorph :
    IsLocalDiffeomorph (J.prod I₁) I ∞ f := by
  intro z
  obtain ⟨p,i,hz⟩ := normalizationRealNormalProjectiveChart_cover z.1
  let c := normalizationRealNormalProjectiveChart p i
  let d := projectivizedFourTangentChart W (idx p) i
  have hc : c ∈ IsManifold.maximalAtlas J ∞ N :=
    (contDiffGroupoid ∞ J).subset_maximalAtlas ⟨(p,i),rfl⟩
  have hd : d ∈ IsManifold.maximalAtlas I ∞ Y :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas ⟨(idx p,i),rfl⟩
  let A : PartialDiffeomorph J J N (U × U) ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hc
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hc }
  let B : PartialDiffeomorph I I Y H ∞ :=
    { toPartialEquiv := d.toPartialEquiv
      open_source := d.open_source
      open_target := d.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hd
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hd }
  let R := opensInclusion_partialDiffeomorph (I := I₁) T ⟨t₀⟩
  let K := (PartialDiffeomorph.prodMap A R).trans projectiveTangentCollarModelDiffeomorph.toPartialDiffeomorph
  let D := K.trans B.symm
  have hData (q : N × T) (hq : q.1 ∈ c.source) :
      f q ∈ d.source ∧ d (f q) = K q := by
    have h := normalizationRealFixedProjectiveCollarMap_chart p i q hq
    exact ⟨h.1,I.injective h.2⟩
  refine ⟨D,?_,?_⟩
  · change ((z.1 ∈ c.source ∧ z.2 ∈ R.source) ∧ True) ∧ K z ∈ d.target
    rw [← (hData z hz).2]
    exact ⟨⟨⟨hz,mem_univ _⟩,trivial⟩,d.map_source (hData z hz).1⟩
  · intro q hq
    have h := hData q hq.1.1.1
    change f q = d.symm (K q)
    rw [← h.2,d.left_inv h.1]

/-- The expanded projective tangent filling is compact Hausdorff and
its natural smooth atlas has positive transition Jacobians. -/
theorem normalizationRealCollaredProjectiveTangent_compactHausdorff :
    CompactSpace Y ∧ T2Space Y := by
  letI : CompactSpace W := normalizationRealFixedFilling_compactHausdorff.1
  letI : T2Space W := normalizationRealFixedFilling_compactHausdorff.2
  exact projectivizedFourTangentBundle_compactHausdorff W

theorem normalizationRealCollaredProjectiveTangent_isManifold :
    IsManifold I ∞ Y := projectiveCollarTotalSmooth

theorem normalizationRealCollaredProjectiveTangent_positiveJacobianAtlas :
    PositiveJacobianAtlas I Y := projectivizedFourTangent_positiveJacobianAtlas W

/-- The zero slice of the actual projective collar covers the full
manifold boundary, since the original base zero slice covers its boundary. -/
theorem normalizationRealFixedProjectiveCollarMap_zero_range :
    range (fun n : N => f (n,t₀)) = I.boundary Y := by
  ext y
  rw [show y ∈ I.boundary Y ↔ I4.IsBoundaryPoint y.proj from
    projectivizedFourTangent_isBoundaryPoint_iff W y]
  change _ ↔ y.proj ∈ I4.boundary W
  rw [← show range (fun p : F => base (p,t₀)) = I4.boundary W from normalizationRealFixedFillingExpandedBoundary_eq]
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n.proj,(normalizationRealFixedProjectiveCollarMap_data (n,t₀)).1.symm⟩
  · rintro ⟨p,hp⟩
    have hy : y ∈ range f := by
      rw [normalizationRealFixedProjectiveCollarMap_range]
      exact ⟨(p,t₀),hp⟩
    obtain ⟨⟨n,t⟩,rfl⟩ := hy
    have hEq : (p,t₀) = (n.proj,t) := normalizationRealFixedFillingCollarBase_injective
      (hp.trans (normalizationRealFixedProjectiveCollarMap_data (n,t)).1)
    have ht : t = t₀ := (congrArg (fun z : F × T => z.2) hEq).symm
    subst t
    exact ⟨n,rfl⟩

/-- A smooth marked product collar of the full boundary of the compact
oriented projectivized tangent filling, marked by the actual normal
projective bundle of the resolved complex cylinder. -/
def normalizationRealFixedProjectiveMarkedCollar :
    SmoothMarkedBoundaryCollar J I N Y :=
  ⟨normalizationRealFixedProjectiveCollarMap_isLocalDiffeomorph.image,T,t₀.property,
    IsLocalDiffeomorph.diffeomorphToOpenRange normalizationRealFixedProjectiveCollarMap_isLocalDiffeomorph
      normalizationRealFixedProjectiveCollarMap_injective⟩

theorem normalizationRealFixedProjectiveMarkedCollar_zero_range :
    range normalizationRealFixedProjectiveMarkedCollar.zeroSection = I.boundary Y :=
  normalizationRealFixedProjectiveCollarMap_zero_range

end

end Uniruledness.AbelianCover
