import Uniruledness.AbelianCover.NormalizationExceptionalDivisorNormalRefinement
import Uniruledness.AbelianCover.NormalizationNormalFrameOrientation

/-!
# Global restriction of closed forms to the exceptional preimage
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Filter MeasureTheory Set Uniruledness.AppendixA
open scoped BigOperators ContDiff Topology

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev M := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev X := Fin 2 → ℂ

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)
private abbrev c (i : R.indices) := (R.analyticChart i).chart
private abbrev A := holomorphicAtlasDerivative (c R)

private theorem transition_analytic (i j : R.indices) (x : V)
    (hx : x ∈ ((c R i).symm.trans (c R j)).source) :
    AnalyticAt ℂ ((c R i).symm.trans (c R j)) x :=
  (R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2

variable (B : smoothCompatibleChartForms (c R) (A R) 4)

local instance (i : R.indices) : Decidable (Nonempty (NormalizationRayZeroFrameData R i)) := Classical.propDecidable _

private def weightedTest (i : R.indices) (y : V) : V [⋀^Fin 4]→L[ℝ] ℝ :=
  R.weight i ((c R i).symm y) • B.val i y

private def weightCompact (i : R.indices) : Set V := (c R i) '' tsupport (R.weight i)

private theorem weightCompact_isCompact (i : R.indices) : IsCompact (R.weightCompact i) :=
  (isClosed_closure.isCompact).image_of_continuousOn ((c R i).continuousOn.mono (R.weight_support i))

private theorem weightCompact_subset (i : R.indices) : R.weightCompact i ⊆ (c R i).target :=
  image_subset_iff.mpr fun _ hq => (c R i).map_source (R.weight_support i hq)

private theorem weightedTest_contDiffOn (i : R.indices) :
    ContDiffOn ℝ 2 (R.weightedTest B i) (c R i).target :=
  ((R.weight_smooth i i).of_le (by simp)).smul ((smoothCompatibleChartForms_smooth B.property i).of_le (by simp))

private theorem weightedTest_zero (i : R.indices) (y : V) (hy : y ∈ (c R i).target)
    (hK : y ∉ R.weightCompact i) : R.weightedTest B i y = 0 := by
  have hSupp : (c R i).symm y ∉ tsupport (R.weight i) :=
    fun h => hK ⟨(c R i).symm y, h, (c R i).right_inv hy⟩
  unfold weightedTest
  rw [image_eq_zero_of_notMem_tsupport hSupp, zero_smul]

section SectionIntegral

variable {g : R.indices → R.indices → V → ℂ} (m : ChartHermitianLineMetric (c R) g)
  (s : ChartHolomorphicLineSection (c R) g)

private def sectionLocalCurvature (r : ℝ) (hr : 0 < r) (i : R.indices) (y : V) :=
  hermitianLineCurvature ((m.localizeAtSection s (normalDiskCutoffScale r)
    (by unfold normalDiskCutoffScale; positivity)).density i) y

private def sectionLocalTestIntegral (b : Module.Basis (Fin 6) ℝ V) (i : R.indices) (r : ℝ) : ℝ :=
  if hr : 0 < r then
    ∫ y in (c R i).target, coordinateWedgeTwo (R.sectionLocalCurvature m s r hr i y) (R.weightedTest B i y) b
  else 0

end SectionIntegral

private abbrev localTestIntegral (b : Module.Basis (Fin 6) ℝ V) (i : R.indices) (r : ℝ) : ℝ :=
  R.sectionLocalTestIntegral B R.boundaryPreimageMetric R.boundaryPreimageSection b i r

/-- The normal-chart contribution to the restriction integral, with
the top-form basis converted to the oriented split frame. -/
def exceptionalRestrictionChartIntegral (b : Module.Basis (Fin 6) ℝ V) (v : Module.Basis (Fin 4) ℝ X)
    (i : R.indices) (D : NormalizationRayZeroFrameData R i) : ℝ :=
  let e := rayZeroNormalProductEquiv D.index
  let N := normalizationRayZeroProductChart (R.analyticChart i) D.index
  let bN := rayZeroNormalRealBasis D.index v
  bN.det b * (∫ x in {x | (x, 0) ∈ N.target}, R.weightedTest B i (e.symm (x, 0)) (fun j => e.symm (v j, 0)))

section SectionRestriction

variable {g : R.indices → R.indices → V → ℂ} (m : ChartHermitianLineMetric (c R) g)
  (s : ChartHolomorphicLineSection (c R) g)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem sectionLocalTestIntegral_tendsto_normal
    (b : Module.Basis (Fin 6) ℝ V) (v : Module.Basis (Fin 4) ℝ X)
    (i : R.indices) (D : NormalizationRayZeroFrameData R i) (u : V → ℂ)
    (hu : ∀ y ∈ (c R i).target, AnalyticAt ℂ u y ∧ u y ≠ 0)
    (hSection : ∀ y ∈ (c R i).target, s.coefficient i y * u y = y D.index) :
    Tendsto (R.sectionLocalTestIntegral B m s b i) (𝓝[>] (0 : ℝ))
      (𝓝 (R.exceptionalRestrictionChartIntegral B b v i D * (-4 * Real.pi))) := by
  let e := rayZeroNormalProductEquiv D.index
  let bN := rayZeroNormalRealBasis D.index v
  have hBasis : (bN : Fin 6 → V) = e.symm ∘ normalProductFrame v := by
    funext j
    change e.symm (normalProductBasis v j) = e.symm (normalProductFrame v j)
    exact congrArg e.symm (congrFun (normalProductBasis_coe v) j)
  have hVal (θ : V [⋀^Fin 6]→L[ℝ] ℝ) : θ b = bN.det b * θ bN := by
    change θ.toAlternatingMap b = bN.det b * θ.toAlternatingMap bN
    conv_lhs => rw [AlternatingMap.eq_smul_basis_det bN θ.toAlternatingMap]
    rw [_root_.smul_apply, smul_eq_mul, mul_comm]
  have hLocal := D.localizedSectionCurvature_testIntegral_tendsto_normal m s u hu hSection (R.weightCompact_isCompact i)
    (R.weightCompact_subset i) (R.weightedTest_contDiffOn B i) (R.weightedTest_zero B i) v
  have hLim := Tendsto.const_mul (bN.det b) hLocal
  change Tendsto _ _ (𝓝 (bN.det b * ((_ : ℝ) * (-4 * Real.pi)))) at hLim
  rw [← mul_assoc] at hLim
  apply hLim.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  change 0 < r at hr
  rw [sectionLocalTestIntegral, dite_eq_left hr]
  simp only [dite_eq_left hr, ← integral_const_mul]
  apply setIntegral_congr_fun (c R i).open_target.measurableSet
  intro y hy
  change bN.det b * coordinateWedgeTwo (R.sectionLocalCurvature m s r hr i y) (R.weightedTest B i y)
      (e.symm ∘ normalProductFrame v) =
    coordinateWedgeTwo (R.sectionLocalCurvature m s r hr i y) (R.weightedTest B i y) b
  rw [← hBasis, hVal]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem sectionLocalTestIntegral_tendsto_off (b : Module.Basis (Fin 6) ℝ V)
    (i : R.indices) (hOff : ∀ q ∈ (c R i).source, s.coefficient i (c R i q) ≠ 0) :
    Tendsto (R.sectionLocalTestIntegral B m s b i) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  let j (q : M) := if q ∈ (c R i).source then i else (R.cover q).choose
  have hj (q : M) : q ∈ (c R (j q)).source := by
    by_cases h : q ∈ (c R i).source
    · simpa only [j, ite_eq_left h] using h
    · simpa only [j, ite_eq_right h] using (R.cover q).choose_spec
  have hNoZero (q : M) (hq : q ∈ tsupport (R.weight i)) :
      s.coefficient (j q) (c R (j q) q) ≠ 0 := by
    have h := R.weight_support i hq
    simpa only [j, ite_eq_left h] using hOff q h
  obtain ⟨d, hd, hZero⟩ := chartHermitianLineMetric_localized_curvature_zero_on_compact
    m s (isClosed_closure.isCompact) j hj hNoZero
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    normalDiskCutoffScale_tendsto.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd))] with r hr hR
  change 0 < r at hr
  change normalDiskCutoffScale r < d at hR
  rw [sectionLocalTestIntegral, dite_eq_left hr, ← integral_zero]
  apply setIntegral_congr_fun (c R i).open_target.measurableSet
  intro y hy
  change 0 = coordinateWedgeTwo (R.sectionLocalCurvature m s r hr i y) (R.weightedTest B i y) b
  by_cases hK : y ∈ R.weightCompact i
  · obtain ⟨q, hq, rfl⟩ := hK
    have hInv : (c R i).symm (c R i q) = q := (c R i).left_inv (R.weight_support i hq)
    have hCurv : R.sectionLocalCurvature m s r hr i (c R i q) = 0 :=
      hZero (normalDiskCutoffScale r) (by unfold normalDiskCutoffScale; positivity) hR i _ hy (hInv.symm ▸ hq)
    rw [hCurv]
    change 0 = coordinateWedgeTwoLinearLeft _ 0 _
    rw [map_zero]
    rfl
  · rw [R.weightedTest_zero B i y hy hK]
    change 0 = coordinateWedgeTwoLinearRight _ 0 _
    rw [map_zero]
    rfl

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem sectionLocalTestIntegral_sum_constant
    (hg : ∀ i j x, x ∈ ((c R i).symm.trans (c R j)).source → AnalyticAt ℂ (g i j) x)
    (hg₀ : ∀ i j x, x ∈ ((c R i).symm.trans (c R j)).source → g i j x ≠ 0)
    (b : Module.Basis (Fin 6) ℝ V)
    (hClosed : ∀ i y, y ∈ (c R i).target → extDeriv (B.val i) y = 0)
    (r : ℝ) (hr : 0 < r) :
    (∑ i, R.sectionLocalTestIntegral B m s b i r) =
      ∑ i, ∫ y in (c R i).target, coordinateWedgeTwo
        (hermitianLineCurvature (m.density i) y) (R.weightedTest B i y) b := by
  let hT := R.transition_analytic
  let hA i j x hx := (hT i j x hx).differentiableAt.hasFDerivAt
  let m' := m.localizeAtSection s (normalDiskCutoffScale r) (by unfold normalDiskCutoffScale; positivity)
  have hClasses := chartHermitianLineMetric_curvatureClass_eq (c R) (A R) g hT hA hg hg₀ m' m
  rw [Submodule.Quotient.eq] at hClasses
  have hInt := atlasClosedTwoForm_wedgeIntegral_eq_of_exact (c R) (A R) R.weight
    R.weight_sum R.weight_support (fun i j => (R.weight_smooth i j).of_le (by simp))
    (fun i j x hx => (hT i j x hx).contDiffAt) hA b _ _ hClasses B hClosed (μ := volume)
  simp only [sectionLocalTestIntegral, dite_eq_left hr, weightedTest]
  change _ = _
  simp only [show ∀ (a : V [⋀^Fin 2]→L[ℝ] ℝ) (k : ℝ) (b' : V [⋀^Fin 4]→L[ℝ] ℝ),
    coordinateWedgeTwo a (k • b') = k • coordinateWedgeTwo a b' from
      fun a k b' => (coordinateWedgeTwoLinearRight a).map_smul k b',
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact hInt

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restrict the curvature pairing of a line whose section has a simple
normal equation in the selected charts and no zeros in the other charts. -/
theorem sectionRestrictionIntegral_eq
    (hg : ∀ i j x, x ∈ ((c R i).symm.trans (c R j)).source → AnalyticAt ℂ (g i j) x)
    (hg₀ : ∀ i j x, x ∈ ((c R i).symm.trans (c R j)).source → g i j x ≠ 0)
    (b : Module.Basis (Fin 6) ℝ V) (v : Module.Basis (Fin 4) ℝ X)
    (J : Finset R.indices) (D : ∀ j : J, NormalizationRayZeroFrameData R j.val) (u : J → V → ℂ)
    (hu : ∀ (j : J) y, y ∈ (c R j.val).target → AnalyticAt ℂ (u j) y ∧ u j y ≠ 0)
    (hNormal : ∀ (j : J) y, y ∈ (c R j.val).target → s.coefficient j.val y * u j y = y (D j).index)
    (hOff : ∀ i : R.indices, i ∉ J → ∀ q ∈ (c R i).source, s.coefficient i (c R i q) ≠ 0)
    (hClosed : ∀ i y, y ∈ (c R i).target → extDeriv (B.val i) y = 0) :
    (∑ i, ∫ y in (c R i).target, coordinateWedgeTwo
      (hermitianLineCurvature (m.density i) y) (R.weightedTest B i y) b) =
    (∑ j : J, R.exceptionalRestrictionChartIntegral B b v j.val (D j)) * (-4 * Real.pi) := by
  classical
  let L (i : R.indices) := if hi : i ∈ J then R.exceptionalRestrictionChartIntegral B b v i (D ⟨i, hi⟩) else 0
  have hTerm (i : R.indices) : Tendsto (R.sectionLocalTestIntegral B m s b i) (𝓝[>] (0 : ℝ))
      (𝓝 (L i * (-4 * Real.pi))) := by
    by_cases hi : i ∈ J
    · let j : J := ⟨i, hi⟩
      simpa only [L, dite_eq_left hi] using R.sectionLocalTestIntegral_tendsto_normal B m s b v i
        (D j) (u j) (hu j) (hNormal j)
    · simpa only [L, dite_eq_right hi, zero_mul] using R.sectionLocalTestIntegral_tendsto_off B m s b i (hOff i hi)
  have hSum := tendsto_finsetSum Finset.univ fun i _ => hTerm i
  have hReindex : (∑ i, L i) = ∑ j : J, R.exceptionalRestrictionChartIntegral B b v j.val (D j) := by
    calc
      _ = ∑ i ∈ J, L i := (Finset.sum_subset (Finset.subset_univ J) (fun i _ hi => by simp [L, hi])).symm
      _ = ∑ j : J, L j.val := (Finset.sum_coe_sort J L).symm
      _ = _ := Finset.sum_congr rfl (fun j _ => by simp only [L, j.property, dite_eq_left])
  rw [← Finset.sum_mul, hReindex] at hSum
  have hConst (r : ℝ) (hr : 0 < r) := R.sectionLocalTestIntegral_sum_constant B m s hg hg₀ b hClosed r hr
  refine tendsto_nhds_unique ?_ hSum
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  exact (hConst r hr).symm

end SectionRestriction

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem localTestIntegral_tendsto_normal
    (b : Module.Basis (Fin 6) ℝ V) (v : Module.Basis (Fin 4) ℝ X)
    (i : R.indices) (D : NormalizationRayZeroFrameData R i) :
    Tendsto (R.localTestIntegral B b i) (𝓝[>] (0 : ℝ))
      (𝓝 (R.exceptionalRestrictionChartIntegral B b v i D * (-4 * Real.pi))) :=
  R.sectionLocalTestIntegral_tendsto_normal B R.boundaryPreimageMetric R.boundaryPreimageSection b v i D D.factor
    D.factor_analyticAt_ne_zero D.boundaryPreimageSection_mul_factor

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem localTestIntegral_tendsto_off_boundary (b : Module.Basis (Fin 6) ℝ V)
    (i : R.indices) (hOff : ∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) :
    Tendsto (R.localTestIntegral B b i) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply R.sectionLocalTestIntegral_tendsto_off B R.boundaryPreimageMetric R.boundaryPreimageSection b i
  intro q hq
  rw [R.boundaryPreimageSection_coefficient i q hq, ne_eq, R.productEquation_vanishes_iff i q hq,
    Scheme.IdealSheafData.support_comap]
  change p (normalizationComplexPointSupport q) ∉ ((rayBoundaryIdeal ℂ 0).support : Set (toricScheme ℂ))
  rw [rayBoundaryIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact hOff q hq

private theorem localTestIntegral_sum_constant
    (b : Module.Basis (Fin 6) ℝ V)
    (hClosed : ∀ i y, y ∈ (c R i).target → extDeriv (B.val i) y = 0)
    (r : ℝ) (hr : 0 < r) :
    (∑ i, R.localTestIntegral B b i r) =
      ∑ i, ∫ y in (c R i).target, coordinateWedgeTwo
        (hermitianLineCurvature (R.boundaryPreimageMetric.density i) y) (R.weightedTest B i y) b :=
  R.sectionLocalTestIntegral_sum_constant B R.boundaryPreimageMetric R.boundaryPreimageSection
    (fun i j x hx => (R.boundaryPreimageTransition_analyticAt_ne_zero i j x hx).1)
    (fun i j x hx => (R.boundaryPreimageTransition_analyticAt_ne_zero i j x hx).2) b hClosed r hr

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a finite adapted atlas the global exceptional curvature pairing
equals the sum of the divisor restriction integrals. -/
theorem exceptionalRestrictionIntegral_eq
    (b : Module.Basis (Fin 6) ℝ V) (v : Module.Basis (Fin 4) ℝ X)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i))
    (hClosed : ∀ i y, y ∈ (c R i).target → extDeriv (B.val i) y = 0) :
    (∑ i, ∫ y in (c R i).target, coordinateWedgeTwo
      (hermitianLineCurvature (R.boundaryPreimageMetric.density i) y) (R.weightedTest B i y) b) =
    (∑ i : R.indices, if h : Nonempty (NormalizationRayZeroFrameData R i) then
      R.exceptionalRestrictionChartIntegral B b v i (Classical.choice h) else 0) * (-4 * Real.pi) := by
  classical
  let L (i : R.indices) := if h : Nonempty (NormalizationRayZeroFrameData R i) then
    R.exceptionalRestrictionChartIntegral B b v i (Classical.choice h) else 0
  have hTerm (i : R.indices) : Tendsto (R.localTestIntegral B b i) (𝓝[>] (0 : ℝ)) (𝓝 (L i * (-4 * Real.pi))) := by
    by_cases h : Nonempty (NormalizationRayZeroFrameData R i)
    · simpa only [L, dite_eq_left h] using R.localTestIntegral_tendsto_normal B b v i (Classical.choice h)
    · have hOff := (hAdapted i).resolve_right h
      simpa only [L, dite_eq_right h, zero_mul] using R.localTestIntegral_tendsto_off_boundary B b i hOff
  have hSum := tendsto_finsetSum Finset.univ fun i _ => hTerm i
  rw [← Finset.sum_mul] at hSum
  have hConst (r : ℝ) (hr : 0 < r) := R.localTestIntegral_sum_constant B b hClosed r hr
  refine tendsto_nhds_unique ?_ hSum
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  exact (hConst r hr).symm

/-- With an oriented normal basis there is no change-of-basis factor
in the tangential restriction integral. -/
theorem exceptionalRestrictionChartIntegral_oriented (k : Fin 3) (v : Module.Basis (Fin 4) ℝ X)
    (i : R.indices) (D : NormalizationRayZeroFrameData R i) :
    R.exceptionalRestrictionChartIntegral B (rayZeroNormalRealBasis k v) v i D =
      ∫ x in {x | (x, 0) ∈ (normalizationRayZeroProductChart (R.analyticChart i) D.index).target},
        R.weightedTest B i ((rayZeroNormalProductEquiv D.index).symm (x, 0))
          (fun j => (rayZeroNormalProductEquiv D.index).symm (v j, 0)) := by
  dsimp only [exceptionalRestrictionChartIntegral]
  rw [rayZeroNormalRealBasis_det, one_mul]

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
