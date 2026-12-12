import Uniruledness.AbelianCover.HermitianNormalProductDivisorLimit
import Uniruledness.AbelianCover.NormalizationExceptionalDivisorProduct
import Uniruledness.AbelianCover.NormalizationRayZeroProductCoordinates

/-!
# The localized curvature in an actual exceptional normal chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Filter MeasureTheory Set ContinuousAlternatingMap Uniruledness.AppendixA
open scoped ContDiff Topology

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev M := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev W := (Fin 2 → ℂ) × ℂ

private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart

/-- An affine generator whose analytic coefficient is the normal
coordinate on the chosen chart. -/
structure NormalizationRayZeroFrameData (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) where
  index : Fin 3
  vertex : MaximalChart
  facet_eq : chartFacet vertex index = 0
  vertexProjection : ∀ y ∈ (c R i).target,
    normalizationComplexProjection ((c R i).symm y) = toricComplexVertexMap vertex y
  sheet : ULift CoverCharacter
  avoidOtherSheets : ∀ q ∈ (c R i).source, ∀ a : ULift CoverCharacter, a ≠ sheet →
    normalizationComplexPointSupport q ∉ (R.sheet a).ker.support
  center_mem : i.val ∈ (c R i).source
  generator : Γ(Z, R.algebraicOpen i)
  generator_span : ((rayBoundaryIdeal ℂ 0).comap p).ideal ⟨R.algebraicOpen i, R.isAffineOpen i⟩ =
    Ideal.span {generator}
  generator_value : ∀ q ∈ (c R i).source,
    normalizationAffineSectionValue (R.isAffineOpen i) generator q = c R i q index

namespace NormalizationRayZeroFrameData

variable {R : NormalizationExceptionalDivisorAtlas} {i : R.indices} (D : NormalizationRayZeroFrameData R i)

private def factorUnit : Γ(Z, R.algebraicOpen i)ˣ :=
  (R.productEquation_associated i i.val D.center_mem _ D.generator_span).choose

private theorem factorUnit_eq :
    R.productEquation i * (D.factorUnit : Γ(Z, R.algebraicOpen i)) = D.generator :=
  (R.productEquation_associated i i.val D.center_mem _ D.generator_span).choose_spec

/-- The holomorphic unit converting the product equation to the normal coordinate. -/
def factor (y : V) : ℂ :=
  normalizationAffineSectionValue (R.isAffineOpen i) (D.factorUnit : Γ(Z, R.algebraicOpen i)) ((c R i).symm y)

theorem factor_analyticAt_ne_zero (y : V) (hy : y ∈ (c R i).target) :
    AnalyticAt ℂ D.factor y ∧ D.factor y ≠ 0 := by
  have hQ := R.subordinate i _ ((c R i).map_target hy)
  refine ⟨normalizationAffineSectionValue_analyticAt (R.isAffineOpen i) _ (R.analyticChart i) y hy hQ, ?_⟩
  unfold factor normalizationAffineSectionValue
  rw [dite_eq_left hQ]
  exact (D.factorUnit.isUnit.map _).ne_zero

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normal coordinate is the product coefficient multiplied by the
evaluated regular unit. -/
theorem boundaryPreimageSection_mul_factor (y : V) (hy : y ∈ (c R i).target) :
    R.boundaryPreimageSection.coefficient i y * D.factor y = y D.index := by
  let q := (c R i).symm y
  have hq : q ∈ (c R i).source := (c R i).map_target hy
  have hY : c R i q = y := (c R i).right_inv hy
  have hQ := R.subordinate i q hq
  rw [← hY, R.boundaryPreimageSection_coefficient i q hq]
  have hF : D.factor (c R i q) =
      normalizationAffineSectionValue (R.isAffineOpen i) (D.factorUnit : Γ(Z, R.algebraicOpen i)) q := by
    unfold factor
    rw [(c R i).left_inv hq]
  rw [hF, ← D.generator_value q hq]
  unfold normalizationAffineSectionValue
  rw [dite_eq_left hQ, dite_eq_left hQ, dite_eq_left hQ, ← map_mul, D.factorUnit_eq]

/-- The reference metric expressed in the frame with normal-coordinate
section coefficient. -/
def normalReferenceDensity (z : W) : ℝ :=
  let y := (rayZeroNormalProductEquiv D.index).symm z
  R.boundaryPreimageMetric.density i y / Complex.normSq (D.factor y)

/-- This density is smooth and positive throughout the chart target. -/
theorem normalReferenceDensity_smooth_pos :
    ContDiffOn ℝ 2 D.normalReferenceDensity ((normalizationRayZeroProductChart (R.analyticChart i) D.index).target) ∧
    ∀ z ∈ (normalizationRayZeroProductChart (R.analyticChart i) D.index).target, 0 < D.normalReferenceDensity z := by
  let e := rayZeroNormalProductEquiv D.index
  let T := (normalizationRayZeroProductChart (R.analyticChart i) D.index).target
  have hT (z : W) (hz : z ∈ T) : e.symm z ∈ (c R i).target := hz
  have hE : ContDiff ℝ 2 (e.symm : W → V) := (e.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff
  have hRef : ContDiffOn ℝ 2 (fun z => R.boundaryPreimageMetric.density i (e.symm z)) T :=
    ((R.boundaryPreimageMetric.smooth i).of_le (by simp)).comp
      hE.contDiffOn hT
  have hU : ContDiffOn ℝ 2 (fun z => D.factor (e.symm z)) T := by
    intro z hz
    have hA : AnalyticAt ℂ (fun z => D.factor (e.symm z)) z :=
      (D.factor_analyticAt_ne_zero _ (hT z hz)).1.comp (e.symm.toContinuousLinearMap.analyticAt z)
    exact ((hA.contDiffAt : ContDiffAt ℂ 2 _ _).restrict_scalars ℝ).contDiffWithinAt
  have hR := Complex.reCLM.contDiff.comp_contDiffOn hU
  have hI := Complex.imCLM.contDiff.comp_contDiffOn hU
  have hNorm : ContDiffOn ℝ 2 (fun z => Complex.normSq (D.factor (e.symm z))) T :=
    (hR.mul hR).add (hI.mul hI)
  refine ⟨hRef.div hNorm (fun z hz => (Complex.normSq_pos.mpr (D.factor_analyticAt_ne_zero _ (hT z hz)).2).ne'), ?_⟩
  intro z hz
  exact div_pos (R.boundaryPreimageMetric.positive i _ (hT z hz))
    (Complex.normSq_pos.mpr (D.factor_analyticAt_ne_zero _ (hT z hz)).2)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Localizing the actual exceptional product section gives the same
curvature as localizing the normal coordinate in its normal frame. -/
theorem localizedCurvature_eq_normalReferenceDensity {δ : ℝ} (hδ : 0 < δ) (y : V) (hy : y ∈ (c R i).target) :
    hermitianLineCurvature ((R.boundaryPreimageMetric.localizeAtSection R.boundaryPreimageSection δ hδ).density i) y =
      (hermitianLineCurvature (fun z => localizedReferenceDensity δ (D.normalReferenceDensity z) (normalProductNormSq z))
        (rayZeroNormalProductEquiv D.index y)).compContinuousLinearMap
          ((rayZeroNormalProductEquiv D.index).toContinuousLinearMap.restrictScalars ℝ) := by
  let e := rayZeroNormalProductEquiv D.index
  let A := normalizationRayZeroProductChart (R.analyticChart i) D.index
  have hA : e y ∈ A.target := by
    change e.symm (e y) ∈ (c R i).target
    rwa [e.symm_apply_apply]
  obtain ⟨hSmooth, hPos⟩ := D.normalReferenceDensity_smooth_pos
  have hM := hSmooth.contDiffAt (A.open_target.mem_nhds hA)
  have hT : ContDiffAt ℝ 2 (normalProductNormSq (X := Fin 2 → ℂ)) (e y) :=
    normalProductNormSq_contDiff.contDiffAt
  have hNear : (R.boundaryPreimageMetric.localizeAtSection R.boundaryPreimageSection δ hδ).density i =ᶠ[𝓝 y]
      fun v => localizedReferenceDensity δ (D.normalReferenceDensity (e v)) (normalProductNormSq (e v)) *
        Complex.normSq (D.factor v) := by
    filter_upwards [(c R i).open_target.eventually_mem hy] with v hv
    have hEq := congrArg Complex.normSq (D.boundaryPreimageSection_mul_factor v hv)
    rw [map_mul] at hEq
    unfold normalProductNormSq normalReferenceDensity
    change _ = localizedReferenceDensity δ (R.boundaryPreimageMetric.density i (e.symm (e v)) /
      Complex.normSq (D.factor (e.symm (e v)))) (Complex.normSq (v D.index)) * Complex.normSq (D.factor v)
    rw [e.symm_apply_apply, ← hEq]
    exact localizedReferenceDensity_frameChange hδ (R.boundaryPreimageMetric.positive i v hv)
      (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr (D.factor_analyticAt_ne_zero v hv).2)
  have hCurv := hermitianLineCurvature_pullback (e.toContinuousLinearMap.analyticAt y)
    (localizedReferenceDensity_contDiffAt hδ hM hT (hPos _ hA) (Complex.normSq_nonneg _))
    (localizedReferenceDensity_pos hδ (hPos _ hA) (Complex.normSq_nonneg _))
    (D.factor_analyticAt_ne_zero y hy).1 (D.factor_analyticAt_ne_zero y hy).2 hNear
  rw [(e.toContinuousLinearMap.hasFDerivAt.restrictScalars ℝ).fderiv] at hCurv
  exact hCurv

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- With a compactly supported test in an actual exceptional chart,
the localized curvature integral tends to the tangential restriction. -/
theorem localizedCurvature_testIntegral_tendsto {n : ℕ}
    {β : V → V [⋀^Fin n]→L[ℝ] ℝ} {K : Set V}
    (hK : IsCompact K) (hKU : K ⊆ (c R i).target)
    (hβ : ContDiffOn ℝ 2 β (c R i).target) (hβ₀ : ∀ y ∈ (c R i).target, y ∉ K → β y = 0)
    (v : Fin n → Fin 2 → ℂ) :
    let e := rayZeroNormalProductEquiv D.index
    let A := normalizationRayZeroProductChart (R.analyticChart i) D.index
    Tendsto (fun r : ℝ => if hr : 0 < r then
      ∫ y in (c R i).target, coordinateWedgeTwo
        (hermitianLineCurvature ((R.boundaryPreimageMetric.localizeAtSection R.boundaryPreimageSection
          (normalDiskCutoffScale r) (by unfold normalDiskCutoffScale; positivity)).density i) y)
        (β y) (e.symm ∘ normalProductFrame v)
      else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 ((∫ x in {x | (x, 0) ∈ A.target},
        β (e.symm (x, 0)) (fun j => e.symm (v j, 0))) * (-4 * Real.pi))) := by
  let e := rayZeroNormalProductEquiv D.index
  let A := normalizationRayZeroProductChart (R.analyticChart i) D.index
  let B := e.symm.toContinuousLinearMap.restrictScalars ℝ
  let L : (V [⋀^Fin n]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin n]→L[ℝ] ℝ) := compContinuousLinearMapCLM B
  let β' (z : W) := L (β (e.symm z))
  have hInv (z : W) (hz : z ∈ A.target) : e.symm z ∈ (c R i).target := hz
  have hA : A.target = e '' (c R i).target := by
    ext z
    constructor
    · intro hz
      exact ⟨e.symm z, hInv z hz, e.apply_symm_apply z⟩
    · rintro ⟨y, hy, rfl⟩
      change e.symm (e y) ∈ (c R i).target
      rwa [e.symm_apply_apply]
  have hβ' : ContDiffOn ℝ 2 β' A.target :=
    L.contDiff.comp_contDiffOn (hβ.comp B.contDiff.contDiffOn hInv)
  have hZero (z : W) (hz : z ∈ A.target) (hZ : z ∉ e '' K) : β' z = 0 := by
    have hNK : e.symm z ∉ K := fun h => hZ ⟨e.symm z, h, e.apply_symm_apply z⟩
    simp only [β', hβ₀ (e.symm z) (hInv z hz) hNK, _root_.map_zero]
  obtain ⟨hM, hM₀⟩ := D.normalReferenceDensity_smooth_pos
  have hLim := localizedReferenceDensity_productCurvature_setIntegral_tendsto volume A.open_target
    (hK.image e.continuous) (hA ▸ image_mono hKU) hM hM₀ hβ' hZero v
  apply hLim.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  change 0 < r at hr
  let δ := normalDiskCutoffScale r
  have hδ : 0 < δ := by unfold δ normalDiskCutoffScale; positivity
  let κ := hermitianLineCurvature (fun z : W => localizedReferenceDensity δ (D.normalReferenceDensity z) (normalProductNormSq z))
  let w := normalProductFrame v
  change (∫ z in A.target, coordinateWedgeTwo (κ z) (β' z) w) =
    if h : 0 < r then ∫ y in (c R i).target,
      coordinateWedgeTwo (hermitianLineCurvature ((R.boundaryPreimageMetric.localizeAtSection
        R.boundaryPreimageSection δ hδ).density i) y) (β y) (e.symm ∘ w)
    else 0
  rw [dite_eq_left hr, hA, (rayZeroNormalProductEquiv_measurePreserving D.index).setIntegral_image_emb
    e.toHomeomorph.isClosedEmbedding.measurableEmbedding]
  apply setIntegral_congr_fun (c R i).open_target.measurableSet
  intro y hy
  change coordinateWedgeTwo (κ (e y)) (β' (e y)) w =
    coordinateWedgeTwo (hermitianLineCurvature ((R.boundaryPreimageMetric.localizeAtSection
      R.boundaryPreimageSection δ hδ).density i) y) (β y) (e.symm ∘ w)
  rw [D.localizedCurvature_eq_normalReferenceDensity hδ y hy]
  let F := e.toContinuousLinearMap.restrictScalars ℝ
  have hPull : β y = (β' (e y)).compContinuousLinearMap F := by
    ext u
    change β y u = β (e.symm (e y)) (B ∘ F ∘ u)
    rw [e.symm_apply_apply]
    congr 1
    funext j
    exact (e.symm_apply_apply (u j)).symm
  have hFrame : F ∘ (e.symm ∘ w) = w := funext fun j => e.apply_symm_apply (w j)
  rw [hPull, coordinateWedgeTwo_pullback, ContinuousAlternatingMap.compContinuousLinearMap_apply, hFrame]

end NormalizationRayZeroFrameData

end

end Uniruledness.AbelianCover
