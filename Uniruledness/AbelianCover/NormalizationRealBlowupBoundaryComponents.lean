import Uniruledness.AbelianCover.NormalizationRealBlowupBoundaryInclusions
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph

/-!
# Smooth identification of the two resolved cylinder boundary components
-/

namespace Uniruledness.AbelianCover

open Function Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 3 → ℂ
private abbrev W := Fin 6 → ℝ
private abbrev N := NormalizationRealNormalProjectiveBundle
private abbrev X := NormalizationRealCylinderBlowup
private abbrev E := EuclideanSpace ℝ (Fin 7)
private abbrev H := EuclideanHalfSpace 7
private abbrev I := 𝓡∂ 7
private abbrev J := 𝓘(ℝ, U × U)
private abbrev K := 𝓘(ℝ, V)
private abbrev B := 𝓘(ℝ, W)
private abbrev L := normalizationCylinderHalfSpaceLinearEquiv
private abbrev Lb := normalizationBlowupHalfSpaceLinearEquiv

local instance blowupComponentsNativeCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance blowupComponentsNativeSmooth : IsManifold K ω Z := normalizationComplexPoints_isRealManifold
local instance blowupComponentsNormalCharts : ChartedSpace (U × U) N := normalizationRealNormalProjectiveChartedSpace
local instance blowupComponentsNormalSmooth : IsManifold J ∞ N := normalizationRealNormalProjective_isManifold
local instance blowupComponentsNormalCompact : CompactSpace N := normalizationRealNormalProjectiveBundle_compactHausdorff.1
local instance blowupComponentsAmbientCharts : ChartedSpace H X := normalizationRealBlowupChartedSpace
local instance blowupComponentsAmbientSmooth : IsManifold I ∞ X := normalizationRealBlowup_isManifold
local instance blowupComponentsAmbientHausdorff : T2Space X := normalizationRealBlowup_compactHausdorff.2
private abbrev Bd := I.boundary X

local instance blowupComponentsBoundaryCharts : ChartedSpace W Bd :=
  linearBoundaryChartedSpace I (halfSpaceLinearBoundaryCoordinates 6)
local instance blowupComponentsBoundarySmooth : IsManifold B ∞ Bd :=
  linearBoundary_isManifold I (halfSpaceLinearBoundaryCoordinates 6)

/-- The outer face is an actual map into the manifold boundary. -/
def normalizationRealBlowupOuterBoundaryMap (z : Z) : Bd :=
  ⟨normalizationRealBlowupOuterInclusion z, normalizationRealBlowupOuterInclusion_isBoundaryPoint z⟩

/-- The exceptional face is an actual map into the manifold boundary. -/
def normalizationRealBlowupExceptionalBoundaryMap (n : N) : Bd :=
  ⟨Sum.inr n, normalizationRealBlowup_exceptional_isBoundaryPoint n⟩

theorem normalizationRealBlowupOuterBoundaryMap_contMDiff :
    ContMDiff K B ∞ normalizationRealBlowupOuterBoundaryMap :=
  (linearBoundary_contMDiff_into_iff I (halfSpaceLinearBoundaryCoordinates 6) K
    normalizationRealBlowupOuterBoundaryMap).mpr normalizationRealBlowupOuterInclusion_contMDiff

theorem normalizationRealBlowupExceptionalBoundaryMap_contMDiff :
    ContMDiff J B ∞ normalizationRealBlowupExceptionalBoundaryMap :=
  (linearBoundary_contMDiff_into_iff I (halfSpaceLinearBoundaryCoordinates 6) J
    normalizationRealBlowupExceptionalBoundaryMap).mpr normalizationRealBlowupExceptionalInclusion_contMDiff

theorem normalizationRealBlowupBoundaryMap_disjoint :
    Disjoint (range normalizationRealBlowupOuterBoundaryMap) (range normalizationRealBlowupExceptionalBoundaryMap) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨z,rfl⟩ ⟨n,hn⟩
  exact (Set.disjoint_left.mp normalizationRealBlowup_boundary_components_disjoint)
    (mem_range_self z) ⟨n,congrArg Subtype.val hn⟩

theorem normalizationRealBlowupBoundaryMap_cover :
    range normalizationRealBlowupOuterBoundaryMap ∪ range normalizationRealBlowupExceptionalBoundaryMap = univ := by
  apply Set.eq_univ_of_forall
  intro p
  have hp : p.val ∈ I.boundary X := p.property
  rw [normalizationRealBlowup_boundary_eq] at hp
  rcases hp with ⟨z,hz⟩ | ⟨n,hn⟩
  · exact Or.inl ⟨z,Subtype.ext hz⟩
  · exact Or.inr ⟨n,Subtype.ext hn⟩

private theorem outerRange_eq_compl : range normalizationRealBlowupOuterBoundaryMap =
    (range normalizationRealBlowupExceptionalBoundaryMap)ᶜ := by
  ext p
  constructor
  · exact fun hp hn => Set.disjoint_left.mp normalizationRealBlowupBoundaryMap_disjoint hp hn
  · intro hn
    have h : p ∈ range normalizationRealBlowupOuterBoundaryMap ∪ range normalizationRealBlowupExceptionalBoundaryMap := by
      rw [normalizationRealBlowupBoundaryMap_cover]
      trivial
    exact h.resolve_right hn

private theorem exceptionalRange_eq_compl : range normalizationRealBlowupExceptionalBoundaryMap =
    (range normalizationRealBlowupOuterBoundaryMap)ᶜ := by
  rw [outerRange_eq_compl, compl_compl]

/-- The original normalization is an open and closed component of the
actual boundary. -/
def normalizationRealBlowupOuterBoundary : Opens Bd :=
  ⟨range normalizationRealBlowupOuterBoundaryMap, by
    rw [outerRange_eq_compl]
    exact (isCompact_range normalizationRealBlowupExceptionalBoundaryMap_contMDiff.continuous).isClosed.isOpen_compl⟩

/-- The exceptional projective bundle is the complementary open
and closed part of the actual boundary. -/
def normalizationRealBlowupExceptionalBoundary : Opens Bd :=
  ⟨range normalizationRealBlowupExceptionalBoundaryMap, by
    rw [exceptionalRange_eq_compl]
    exact (isCompact_range normalizationRealBlowupOuterBoundaryMap_contMDiff.continuous).isClosed.isOpen_compl⟩

private abbrev BO := ↥normalizationRealBlowupOuterBoundary
private abbrev BN := ↥normalizationRealBlowupExceptionalBoundary

private def outerMap (z : Z) : BO := ⟨normalizationRealBlowupOuterBoundaryMap z, mem_range_self z⟩
private def exceptionalMap (n : N) : BN := ⟨normalizationRealBlowupExceptionalBoundaryMap n, mem_range_self n⟩

private theorem outerMap_contMDiff : ContMDiff K B ∞ outerMap :=
  (ContMDiff.subtypeVal_comp_iff normalizationRealBlowupOuterBoundary outerMap).mp
    normalizationRealBlowupOuterBoundaryMap_contMDiff

private theorem exceptionalMap_contMDiff : ContMDiff J B ∞ exceptionalMap :=
  (ContMDiff.subtypeVal_comp_iff normalizationRealBlowupExceptionalBoundary exceptionalMap).mp
    normalizationRealBlowupExceptionalBoundaryMap_contMDiff

private def outerHomeomorph : Z ≃ₜ BO := by
  let e := Equiv.ofBijective outerMap
    ⟨fun x y h => normalizationRealBlowupOuterInclusion_injective (congrArg (fun p : BO => p.val.val) h),
      fun p => p.property.elim (fun z hz => ⟨z,Subtype.ext hz⟩)⟩
  have hc : Continuous outerMap := outerMap_contMDiff.continuous
  exact e.toHomeomorphOfContinuousClosed hc hc.isClosedMap

private def exceptionalHomeomorph : N ≃ₜ BN := by
  let e := Equiv.ofBijective exceptionalMap
    ⟨fun x y h => Sum.inr.inj (congrArg (fun p : BN => p.val.val) h),
      fun p => p.property.elim (fun n hn => ⟨n,Subtype.ext hn⟩)⟩
  have hc : Continuous exceptionalMap := exceptionalMap_contMDiff.continuous
  exact e.toHomeomorphOfContinuousClosed hc hc.isClosedMap

private theorem outerAmbient_contMDiff : ContMDiff B I ∞ (fun p : BO => p.val.val) :=
  (linearBoundary_contMDiff_inclusion I (halfSpaceLinearBoundaryCoordinates 6)).comp
    (_root_.contMDiff_subtype_val (U := normalizationRealBlowupOuterBoundary))

private theorem exceptionalAmbient_contMDiff : ContMDiff B I ∞ (fun p : BN => p.val.val) :=
  (linearBoundary_contMDiff_inclusion I (halfSpaceLinearBoundaryCoordinates 6)).comp
    (_root_.contMDiff_subtype_val (U := normalizationRealBlowupExceptionalBoundary))

private theorem outer_ambient_eq (p : BO) :
    normalizationRealBlowupOuterInclusion (outerHomeomorph.symm p) = p.val.val :=
  congrArg (fun b : BO => b.val.val) (outerHomeomorph.apply_symm_apply p)

private theorem exceptional_ambient_eq (p : BN) :
    (Sum.inr (exceptionalHomeomorph.symm p) : X) = p.val.val :=
  congrArg (fun b : BN => b.val.val) (exceptionalHomeomorph.apply_symm_apply p)

/-- The inverse of the original boundary parametrization is smooth
in the native analytic chart atlas of the normalization. -/
theorem normalizationRealBlowupOuterBoundaryInverse_contMDiff :
    ContMDiff B K ∞ outerHomeomorph.symm := by
  intro p
  let z := outerHomeomorph.symm p
  let A := (normalizationComplexPoint_has_analyticChart z).choose
  have hz : z ∈ A.chart.source := (normalizationComplexPoint_has_analyticChart z).choose_spec
  let d := (normalizationRealBlowupOuterFreeSheet A z hz).blowupChart
  have hd : d ∈ IsManifold.maximalAtlas I ∞ X :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas ⟨Sum.inl (normalizationRealBlowupOuterFreeSheet A z hz), rfl⟩
  have hc : A.chart ∈ IsManifold.maximalAtlas K ∞ Z :=
    (contDiffGroupoid ∞ K).subset_maximalAtlas (mem_range_self z)
  have hp : p.val.val ∈ d.source := by
    rw [← outer_ambient_eq p]
    exact (normalizationRealBlowupOuterFreeSheet_apply A z hz z hz).1
  have hNear : ∀ᶠ q in 𝓝 p, outerHomeomorph.symm q ∈ A.chart.source :=
    outerHomeomorph.symm.continuous.continuousAt.eventually (A.chart.open_source.eventually_mem hz)
  let f (q : BO) := (normalizationCylinderSideLinear true).symm ((L.symm (I (d q.val.val))).2)
  have hEq : ∀ᶠ q in 𝓝 p, f q = A.chart (outerHomeomorph.symm q) := by
    filter_upwards [hNear] with q hq
    have h := (normalizationRealBlowupOuterFreeSheet_apply A z hz _ hq).2
    change I (d (normalizationRealBlowupOuterInclusion (outerHomeomorph.symm q))) = _ at h
    rw [outer_ambient_eq q] at h
    change (normalizationCylinderSideLinear true).symm ((L.symm (I (d q.val.val))).2) = _
    rw [h, L.symm_apply_apply, (normalizationCylinderSideLinear true).symm_apply_apply]
  have hf0 : f p = A.chart z := hEq.self_of_nhds
  have hdSmooth : ContMDiffAt B I ∞ (fun q : BO => d q.val.val) p :=
    ((contMDiffOn_of_mem_maximalAtlas hd).contMDiffAt (d.open_source.mem_nhds hp)).comp p (outerAmbient_contMDiff p)
  have hCoord := (I.contMDiff (n := ∞)).contMDiffAt.comp p hdSmooth
  have hLin : ContDiff ℝ ∞ (fun u : E => (normalizationCylinderSideLinear true).symm ((L.symm u).2)) :=
    (normalizationCylinderSideLinear true).symm.contDiff.comp (contDiff_snd.comp L.symm.contDiff)
  have hf : ContMDiffAt B 𝓘(ℝ,V) ∞ f p := hLin.contMDiff.contMDiffAt.comp p hCoord
  have hFp : f p ∈ A.chart.target := hf0.symm ▸ A.chart.map_source hz
  apply (((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
    (A.chart.open_target.mem_nhds hFp)).comp p hf).congr_of_eventuallyEq
  filter_upwards [hNear,hEq] with q hq heq
  change outerHomeomorph.symm q = A.chart.symm (f q)
  rw [heq,A.chart.left_inv hq]

/-- The inverse of the exceptional boundary parametrization recovers
the natural projective coordinates at radial coordinate zero. -/
theorem normalizationRealBlowupExceptionalBoundaryInverse_contMDiff :
    ContMDiff B J ∞ exceptionalHomeomorph.symm := by
  intro p
  let n := exceptionalHomeomorph.symm p
  obtain ⟨a,i,hn⟩ := normalizationRealNormalProjectiveChart_cover n
  let c := normalizationRealNormalProjectiveChart a i
  let d := normalizationRealBlowupStandardChart a i
  have hc : c ∈ IsManifold.maximalAtlas J ∞ N :=
    (contDiffGroupoid ∞ J).subset_maximalAtlas ⟨(a,i),rfl⟩
  have hd : d ∈ IsManifold.maximalAtlas I ∞ X :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas ⟨Sum.inr (a,i),rfl⟩
  have hData (y : N) (hy : y ∈ c.source) :
      (Sum.inr y : X) ∈ d.source ∧ I (d (Sum.inr y)) = Lb (0,c y) := by
    have h := (normalizationRealNormalProjectiveChart_source a i y).mp hy
    have hSrc := (normalizationRealBlowupExceptional_mem_chart_iff a i y).mpr h
    refine ⟨(normalizationRealBlowupStandardChart_source a i).symm ▸ hSrc, ?_⟩
    rw [normalizationRealBlowupStandardChart_apply, normalizationRealBlowupPartialChart_exceptional_apply a i y hSrc]
    change _ = Lb (0, normalizationRealNormalProjectiveChart a i y)
    rw [normalizationRealNormalProjectiveChart_apply a i y hy]
  have hp : p.val.val ∈ d.source := by
    rw [← exceptional_ambient_eq p]
    exact (hData n hn).1
  have hNear : ∀ᶠ q in 𝓝 p, exceptionalHomeomorph.symm q ∈ c.source :=
    exceptionalHomeomorph.symm.continuous.continuousAt.eventually (c.open_source.eventually_mem hn)
  let f (q : BN) := (Lb.symm (I (d q.val.val))).2
  have hEq : ∀ᶠ q in 𝓝 p, f q = c (exceptionalHomeomorph.symm q) := by
    filter_upwards [hNear] with q hq
    have h := (hData _ hq).2
    rw [exceptional_ambient_eq q] at h
    change (Lb.symm (I (d q.val.val))).2 = _
    rw [h,Lb.symm_apply_apply]
  have hf₀ : f p = c n := hEq.self_of_nhds
  have hdSmooth : ContMDiffAt B I ∞ (fun q : BN => d q.val.val) p :=
    ((contMDiffOn_of_mem_maximalAtlas hd).contMDiffAt (d.open_source.mem_nhds hp)).comp p (exceptionalAmbient_contMDiff p)
  have hCoord := (I.contMDiff (n := ∞)).contMDiffAt.comp p hdSmooth
  have hLin : ContDiff ℝ ∞ (fun u : E => (Lb.symm u).2) := contDiff_snd.comp Lb.symm.contDiff
  have hf : ContMDiffAt B J ∞ f p := hLin.contMDiff.contMDiffAt.comp p hCoord
  have hFp : f p ∈ c.target := hf₀.symm ▸ c.map_source hn
  apply (((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
    (c.open_target.mem_nhds hFp)).comp p hf).congr_of_eventuallyEq
  filter_upwards [hNear,hEq] with q hq heq
  change exceptionalHomeomorph.symm q = c.symm (f q)
  rw [heq,c.left_inv hq]

/-- The positive face identifies the original complex normalization
with its actual smooth boundary component. -/
def normalizationRealBlowupOuterBoundaryDiffeomorph : Z ≃ₘ^∞⟮K,B⟯ BO :=
  { outerHomeomorph.toEquiv with
    contMDiff_toFun := outerMap_contMDiff
    contMDiff_invFun := normalizationRealBlowupOuterBoundaryInverse_contMDiff }

/-- The exceptional face identifies the normal projective bundle
with its actual smooth boundary component. -/
def normalizationRealBlowupExceptionalBoundaryDiffeomorph : N ≃ₘ^∞⟮J,B⟯ BN :=
  { exceptionalHomeomorph.toEquiv with
    contMDiff_toFun := exceptionalMap_contMDiff
    contMDiff_invFun := normalizationRealBlowupExceptionalBoundaryInverse_contMDiff }

end

end Uniruledness.AbelianCover
