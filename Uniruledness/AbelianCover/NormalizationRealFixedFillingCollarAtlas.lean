import Uniruledness.AbelianCover.NormalizationRealFixedFillingCollar
import Uniruledness.AbelianCover.HalfSpaceProductModel

/-!
# Smooth collar coordinates inside the maximal atlas of the fixed-locus filling
-/

namespace Uniruledness.AbelianCover

open Function Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev W := NormalizationRealFixedFilling
private abbrev U := Fin 3 → ℝ
private abbrev H := EuclideanHalfSpace (3+1)
private abbrev I := 𝓡∂ (3+1)
private abbrev J := 𝓘(ℝ,U)
private abbrev I₁ := 𝓡∂ 1

local instance fixedCollarAtlasFixedCharts : ChartedSpace U F := normalizationRealFixedChartedSpace
local instance fixedCollarAtlasFixedSmooth : IsManifold J ∞ F := normalizationRealFixedPoints_isManifold
local instance fixedCollarAtlasAmbientCharts : ChartedSpace H W := normalizationRealFixedFillingChartedSpace
local instance fixedCollarAtlasAmbientSmooth : IsManifold I ∞ W := normalizationRealFixedFilling_isManifold

/-- Fix a smooth marked collar of the entire actual boundary. -/
def normalizationRealFixedFillingMarkedCollar : SmoothMarkedBoundaryCollar J I F W :=
  Classical.choose normalizationRealFixedFilling_exists_markedBoundaryCollar

theorem normalizationRealFixedFillingMarkedCollar_zeroSection (p : F) :
    normalizationRealFixedFillingMarkedCollar.zeroSection p =
      (normalizationRealFixedFillingBoundaryDiffeomorph p).val :=
  Classical.choose_spec normalizationRealFixedFilling_exists_markedBoundaryCollar p

private abbrev C := normalizationRealFixedFillingMarkedCollar

/-- The time interval of the chosen marked collar. -/
abbrev normalizationRealFixedFillingCollarInterval := C.interval

/-- The actual base point of the collar with these real fixed-locus and
inward-time coordinates. -/
def normalizationRealFixedFillingCollarBase (p : F × normalizationRealFixedFillingCollarInterval) : W :=
  (C.identify p).val

theorem normalizationRealFixedFillingCollarBase_injective :
    Injective normalizationRealFixedFillingCollarBase :=
  fun _ _ h => C.identify.injective (Subtype.ext h)

theorem normalizationRealFixedFillingCollarBase_range :
    range normalizationRealFixedFillingCollarBase = (C.region : Set W) := by
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    exact (C.identify p).property
  · intro hy
    refine ⟨C.identify.symm ⟨y,hy⟩,?_⟩
    exact congrArg Subtype.val (C.identify.apply_symm_apply ⟨y,hy⟩)

/-- The zero-time point of the chosen marked collar. -/
def normalizationRealFixedFillingCollarZero : normalizationRealFixedFillingCollarInterval :=
  ⟨0,C.zero_mem⟩

/-- The zero slice covers precisely the full boundary of the actual
compact fixed-locus filling. -/
theorem normalizationRealFixedFillingCollarBase_zero_range :
    range (fun p : F => normalizationRealFixedFillingCollarBase
      (p,normalizationRealFixedFillingCollarZero)) = I.boundary W := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    change C.zeroSection p ∈ I.boundary W
    rw [normalizationRealFixedFillingMarkedCollar_zeroSection]
    exact (normalizationRealFixedFillingBoundaryDiffeomorph p).property
  · intro hx
    obtain ⟨p,hp⟩ := normalizationRealFixedFillingBoundaryDiffeomorph.surjective ⟨x,hx⟩
    refine ⟨p,?_⟩
    change C.zeroSection p = x
    rw [normalizationRealFixedFillingMarkedCollar_zeroSection]
    exact congrArg Subtype.val hp

private def collarChartPartial (p : F) : PartialDiffeomorph I I W H ∞ := by
  let a := (normalizationRealReflectionChart p).fixedChart
  have ha := (contDiffGroupoid ∞ J).subset_maximalAtlas (normalizationRealReflectionChart_fixed_mem_atlas p)
  let A : PartialDiffeomorph J J F U ∞ :=
    { toPartialEquiv := a.toPartialEquiv
      open_source := a.open_source
      open_target := a.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas ha
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas ha }
  let T := opensInclusion_partialDiffeomorph (I := I₁) C.interval ⟨⟨0,C.zero_mem⟩⟩
  let B := opensInclusion_partialDiffeomorph (I := I) C.region ⟨C.identify (p,⟨0,C.zero_mem⟩)⟩
  exact ((B.symm.trans C.identify.symm.toPartialDiffeomorph).trans (PartialDiffeomorph.prodMap A T)).trans
    (halfSpaceProductModelDiffeomorph 3).toPartialDiffeomorph

/-- A true ambient chart whose coordinates are the inward time followed
by a fixed reflection coordinate chart of the original real normalization. -/
def normalizationRealFixedFillingCollarChart (p : F) : OpenPartialHomeomorph W H :=
  (collarChartPartial p).toOpenPartialHomeomorph

theorem normalizationRealFixedFillingCollarChart_mem_maximalAtlas (p : F) :
    normalizationRealFixedFillingCollarChart p ∈ IsManifold.maximalAtlas I ∞ W :=
  (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).mpr
    ⟨(collarChartPartial p).contMDiffOn_toFun,(collarChartPartial p).contMDiffOn_invFun⟩

/-- The product-domain description of the actual ambient collar chart. -/
theorem normalizationRealFixedFillingCollarChart_source (p : F) (x : W) :
    x ∈ (normalizationRealFixedFillingCollarChart p).source ↔
      ∃ (q : F) (t : normalizationRealFixedFillingCollarInterval), q ∈ (normalizationRealReflectionChart p).fixedChart.source ∧
        normalizationRealFixedFillingCollarBase (q,t) = x := by
  let a := (normalizationRealReflectionChart p).fixedChart
  let B := opensInclusion_partialDiffeomorph (I := I) C.region ⟨C.identify (p,⟨0,C.zero_mem⟩)⟩
  have hB : B.target = (C.region : Set W) := Opens.openPartialHomeomorphSubtypeCoe_target C.region _
  change (((x ∈ B.target ∧ B.symm x ∈ univ) ∧
    (C.identify.symm (B.symm x)).1 ∈ a.source ∧ (C.identify.symm (B.symm x)).2 ∈ univ) ∧ True) ↔ _
  constructor
  · intro hx
    let q := C.identify.symm (B.symm x)
    exact ⟨q.1,q.2,hx.1.2.1,by
      change (C.identify (C.identify.symm (B.symm x))).val = x
      rw [C.identify.apply_symm_apply]
      exact B.right_inv hx.1.1.1⟩
  · rintro ⟨q,t,hq,rfl⟩
    change (((C.identify (q,t)).val ∈ B.target ∧ B.symm (C.identify (q,t)).val ∈ univ) ∧
      (C.identify.symm (B.symm (C.identify (q,t)).val)).1 ∈ a.source ∧
      (C.identify.symm (B.symm (C.identify (q,t)).val)).2 ∈ univ) ∧ True
    have hin : (C.identify (q,t)).val ∈ B.target := hB.symm ▸ (C.identify (q,t)).property
    have hBack : B.symm (C.identify (q,t)).val = C.identify (q,t) :=
      B.left_inv (mem_univ _)
    refine ⟨⟨⟨hin,mem_univ _⟩,?_⟩,trivial⟩
    rw [hBack,C.identify.symm_apply_apply]
    exact ⟨hq,mem_univ _⟩

/-- In its product section the collar chart reads exactly the time and
the fixed real reflection coordinates. -/
theorem normalizationRealFixedFillingCollarChart_apply (p q : F) (t : normalizationRealFixedFillingCollarInterval) :
    I (normalizationRealFixedFillingCollarChart p (normalizationRealFixedFillingCollarBase (q,t))) =
      realHalfSpaceConsLinearEquiv 3 (t.val.val 0,(normalizationRealReflectionChart p).fixedChart q) := by
  let B := opensInclusion_partialDiffeomorph (I := I) C.region ⟨C.identify (p,⟨0,C.zero_mem⟩)⟩
  have hBack : B.symm (C.identify (q,t)).val = C.identify (q,t) :=
    B.left_inv (mem_univ _)
  change realHalfSpaceConsLinearEquiv 3
    ((C.identify.symm (B.symm (C.identify (q,t)).val)).2.val.val 0,
      (normalizationRealReflectionChart p).fixedChart
        (C.identify.symm (B.symm (C.identify (q,t)).val)).1) = _
  rw [hBack,C.identify.symm_apply_apply]

/-- Expand the original atlas to its maximal compatible smooth atlas.
In particular, all of the marked collar charts are actual atlas charts. -/
@[instance_reducible]
def normalizationRealFixedFillingExpandedChartedSpace : ChartedSpace H W where
  atlas := IsManifold.maximalAtlas I ∞ W
  chartAt := chartAt H
  mem_chart_source := mem_chart_source H
  chart_mem_atlas := fun p => IsManifold.chart_mem_maximalAtlas p

private theorem maximal_compatible (e f : OpenPartialHomeomorph W H)
    (he : e ∈ IsManifold.maximalAtlas I ∞ W) (hf : f ∈ IsManifold.maximalAtlas I ∞ W) :
    e.symm.trans f ∈ contDiffGroupoid ∞ I :=
  IsManifold.compatible_of_mem_maximalAtlas he hf

theorem normalizationRealFixedFillingExpanded_isManifold :
    letI := normalizationRealFixedFillingExpandedChartedSpace
    IsManifold I ∞ W := by
  letI : ChartedSpace H W := normalizationRealFixedFillingExpandedChartedSpace
  have h : @HasGroupoid H _ W _ normalizationRealFixedFillingExpandedChartedSpace (contDiffGroupoid ∞ I) :=
    ⟨fun he hf => maximal_compatible _ _ he hf⟩
  exact @IsManifold.mk ℝ _ (EuclideanSpace ℝ (Fin (3+1))) _ _ H _ I ∞ W _
    normalizationRealFixedFillingExpandedChartedSpace h

/-- Expanding the atlas keeps the full zero section equal to the
boundary of the same smooth filling. -/
theorem normalizationRealFixedFillingExpandedBoundary_eq :
    letI := normalizationRealFixedFillingExpandedChartedSpace
    range (fun p : F => normalizationRealFixedFillingCollarBase
      (p,normalizationRealFixedFillingCollarZero)) = I.boundary W :=
  normalizationRealFixedFillingCollarBase_zero_range

/-- The expanded atlas contains each of the collared base charts. -/
theorem normalizationRealFixedFillingCollarChart_mem_expandedAtlas (p : F) :
    letI := normalizationRealFixedFillingExpandedChartedSpace
    normalizationRealFixedFillingCollarChart p ∈ atlas H W :=
  normalizationRealFixedFillingCollarChart_mem_maximalAtlas p

end

end Uniruledness.AbelianCover
