import Uniruledness.AbelianCover.NormalizationRealBlowupBoundaryCollars
import Uniruledness.AbelianCover.NormalizationRealFixedProjectiveCollar
import Uniruledness.AbelianCover.NormalizationRealNormalProjectiveConnected
import Uniruledness.AbelianCover.CompactProductCollarGluing

/-!
# Compact smooth gluing filling the exceptional boundary of the resolved cylinder
-/

namespace Uniruledness.AbelianCover

open Function Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev X := NormalizationRealCylinderBlowup
private abbrev Y := NormalizationRealCollaredProjectiveTangent
private abbrev N := NormalizationRealNormalProjectiveBundle
private abbrev Z := normalizationComplexPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 3 → ℂ
private abbrev H := EuclideanHalfSpace (6+1)
private abbrev I := 𝓡∂ (6+1)
private abbrev J := 𝓘(ℝ,U × U)
private abbrev K := 𝓘(ℝ,V)
private abbrev T := EuclideanHalfSpace 1

local instance resolvedGluingNormalCharts : ChartedSpace (U × U) N := normalizationRealNormalProjectiveChartedSpace
local instance resolvedGluingNormalSmooth : IsManifold J ∞ N := normalizationRealNormalProjective_isManifold
local instance resolvedGluingNormalCompact : CompactSpace N := normalizationRealNormalProjectiveBundle_compactHausdorff.1
local instance resolvedGluingNormalConnected : ConnectedSpace N := normalizationRealNormalProjectiveBundle_connected
local instance resolvedGluingNativeCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance resolvedGluingLeftCharts : ChartedSpace H X := normalizationRealBlowupChartedSpace
local instance resolvedGluingLeftSmooth : IsManifold I ∞ X := normalizationRealBlowup_isManifold
local instance resolvedGluingLeftCompact : CompactSpace X := normalizationRealBlowup_compactHausdorff.1
local instance resolvedGluingLeftT2 : T2Space X := normalizationRealBlowup_compactHausdorff.2
local instance resolvedGluingRightCharts : ChartedSpace H Y := normalizationRealCollaredProjectiveTangentChartedSpace
local instance resolvedGluingRightSmooth : IsManifold I ∞ Y := normalizationRealCollaredProjectiveTangent_isManifold
local instance resolvedGluingRightCompact : CompactSpace Y := normalizationRealCollaredProjectiveTangent_compactHausdorff.1
local instance resolvedGluingRightT2 : T2Space Y := normalizationRealCollaredProjectiveTangent_compactHausdorff.2

/-- Remove only the exceptional face from the resolved cylinder. -/
def normalizationRealBlowupMinusExceptional : Opens X :=
  ⟨(range (Sum.inr : N → X))ᶜ,
    (isCompact_range normalizationRealBlowupExceptionalInclusion_contMDiff.continuous).isClosed.isOpen_compl⟩

/-- The projective tangent cap with its entire zero boundary removed. -/
def normalizationRealCollaredProjectiveInterior : Opens Y :=
  ⟨I.interior Y,I.isOpen_interior (n := ∞) (by simp)⟩

private abbrev A := ↥normalizationRealBlowupMinusExceptional
private abbrev B := ↥normalizationRealCollaredProjectiveInterior

/-- A scalar zero time in a half-space collar is precisely the marked
zero section. -/
theorem smoothMarkedBoundaryCollar_zero_strip_eq_range {E F H K P M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace M] [ChartedSpace K M]
    {I₀ : ModelWithCorners ℝ E H} {I₁ : ModelWithCorners ℝ F K}
    (C : SmoothMarkedBoundaryCollar I₀ I₁ P M) :
    smoothHalfSpaceCollarStrip C.identify {0} = range C.zeroSection := by
  ext x
  constructor
  · rintro ⟨y,⟨p,hp,rfl⟩,rfl⟩
    have ht : p.2 = ⟨0,C.zero_mem⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      ext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      exact hp
    refine ⟨p.1,?_⟩
    change (C.identify (p.1,⟨0,C.zero_mem⟩)).val = (C.identify p).val
    rw [← ht,Prod.mk.eta]
  · rintro ⟨p,rfl⟩
    exact ⟨C.identify (p,⟨0,C.zero_mem⟩),⟨(p,⟨0,C.zero_mem⟩),rfl,rfl⟩,rfl⟩

private theorem positiveHalfCollarInterval_connected (r : ℝ) (hr : 0 < r) :
    ConnectedSpace (positiveHalfCollarInterval r) := by
  let S := Ioo (0 : ℝ) r
  letI : ConnectedSpace S := isConnected_iff_connectedSpace.mp (isConnected_Ioo hr)
  let f (t : S) : positiveHalfCollarInterval r :=
    ⟨⟨halfSpaceTimeVector t.val,by rw [halfSpaceTimeVector_first]; exact t.property.1.le⟩,by
      change 0 < halfSpaceTimeVector t.val 0 ∧ halfSpaceTimeVector t.val 0 < r
      rw [halfSpaceTimeVector_first]
      exact t.property⟩
  have hf : Continuous f :=
    ((halfSpaceTimeVector.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have hs : Surjective f := by
    intro t
    let u : S := ⟨t.val.val 0,t.property⟩
    refine ⟨u,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact halfSpaceTimeVector_of_coordinate _
  exact hs.connectedSpace hf

set_option maxHeartbeats 6200000 in
/-- The actual resolved cylinder and projective tangent cap glue along
their common marked exceptional projective bundle. The retained smooth
overlap is connected. -/
theorem normalizationResolvedNullBordismOverlap_exists :
    ∃ e : OpenPartialHomeomorph A B,
      CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
      ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target ∧
      IsPreconnected e.source := by
  obtain ⟨Co,Cx,_,hCx⟩ := normalizationRealBlowup_exists_markedBoundaryCollars
  let Cy := normalizationRealFixedProjectiveMarkedCollar
  have hX : smoothHalfSpaceCollarStrip Cx.identify {0} = range (Sum.inr : N → X) := by
    rw [smoothMarkedBoundaryCollar_zero_strip_eq_range]
    exact congrArg range (funext hCx)
  have hY : smoothHalfSpaceCollarStrip Cy.identify {0} = I.boundary Y := by
    rw [smoothMarkedBoundaryCollar_zero_strip_eq_range]
    exact normalizationRealFixedProjectiveMarkedCollar_zero_range
  obtain ⟨r₁,hr₁,hR₁⟩ := exists_halfSpaceCollar_closed_radius Cx.interval Cx.zero_mem
  obtain ⟨r₂,hr₂,hR₂⟩ := exists_halfSpaceCollar_closed_radius Cy.interval Cy.zero_mem
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hV₀ (x : T) (hx : x.val 0 ≤ r) : x ∈ Cx.interval := hR₁ x (hx.trans (min_le_left _ _))
  have hV₁ (x : T) (hx : x.val 0 ≤ r) : x ∈ Cy.interval := hR₂ x (hx.trans (min_le_right _ _))
  have hA (x : X) : x ∈ normalizationRealBlowupMinusExceptional ↔
      x ∉ smoothHalfSpaceCollarStrip Cx.identify {0} := by
    rw [hX]
    rfl
  have hB (y : Y) : y ∈ normalizationRealCollaredProjectiveInterior ↔
      y ∉ smoothHalfSpaceCollarStrip Cy.identify {0} := by
    rw [hY]
    exact ((I.isBoundaryPoint_iff_not_isInteriorPoint y).not.trans not_not).symm
  obtain ⟨e,hC,hT,hE,hEi,g,hg,hRange⟩ := exists_compact_productCollar_gluing_with_parametrization
    Cx.identify Cy.identify r hr hV₀ hV₁ normalizationRealBlowupMinusExceptional
      normalizationRealCollaredProjectiveInterior hA hB
  refine ⟨e,hC,hT,hE,hEi,?_⟩
  letI := positiveHalfCollarInterval_connected r hr
  rw [← hRange,← image_univ]
  exact isPreconnected_univ.image g hg.continuousOn

/-- A fixed compact smooth gluing filling the exceptional face. -/
def normalizationResolvedNullBordismOverlap : OpenPartialHomeomorph A B :=
  Classical.choose normalizationResolvedNullBordismOverlap_exists

theorem normalizationResolvedNullBordismOverlap_spec :
    CompactSpace (OpenOverlapGlue normalizationResolvedNullBordismOverlap) ∧
    T2Space (OpenOverlapGlue normalizationResolvedNullBordismOverlap) ∧
    ContMDiffOn I I ∞ normalizationResolvedNullBordismOverlap normalizationResolvedNullBordismOverlap.source ∧
    ContMDiffOn I I ∞ normalizationResolvedNullBordismOverlap.symm normalizationResolvedNullBordismOverlap.target ∧
    IsPreconnected normalizationResolvedNullBordismOverlap.source :=
  Classical.choose_spec normalizationResolvedNullBordismOverlap_exists

/-- The actual compact seven-dimensional null-bordism candidate. -/
abbrev NormalizationResolvedNullBordism := OpenOverlapGlue normalizationResolvedNullBordismOverlap

end

end Uniruledness.AbelianCover
