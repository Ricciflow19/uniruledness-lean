import Uniruledness.AbelianCover.CompactSupportChartExtension
import Uniruledness.AbelianCover.HermitianLocalizedCurvatureWedgeLimit
import Uniruledness.AbelianCover.HermitianNormalProductCurvature

/-!
# The local divisor restriction formula for a variable reference density
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff Topology

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
  [IsScalarTower ℝ ℂ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- Cutoff parameter for a normal disk of scale r. -/
def normalDiskCutoffScale (r : ℝ) : ℝ := r ^ 2 * (1 / 2)
/-- Squared norm of the complex normal coordinate. -/
def normalProductNormSq (x : X × ℂ) : ℝ := Complex.normSq x.2

/-- Positive normal scales give positive cutoff parameters tending to zero. -/
theorem normalDiskCutoffScale_tendsto : Tendsto normalDiskCutoffScale (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h : Continuous normalDiskCutoffScale := (continuous_id.pow 2).mul continuous_const
    simpa only [normalDiskCutoffScale, zero_pow (by decide : 2 ≠ 0), zero_mul] using
      h.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
    change 0 < r at hr
    change 0 < r ^ 2 * (1 / 2)
    positivity

/-- The squared normal coordinate is a smooth real function. -/
theorem normalProductNormSq_contDiff : ContDiff ℝ 2 (normalProductNormSq (X := X)) := by
  have hRe := (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ X ℂ)).contDiff (n := 2)
  have hIm := (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ X ℂ)).contDiff (n := 2)
  exact (hRe.mul hRe).add (hIm.mul hIm)

private theorem normalProductNormSq_ae_pos (μ : Measure X) [IsAddHaarMeasure μ] :
    ∀ᵐ q ∂μ.prod (volume : Measure ℂ), 0 < normalProductNormSq q := by
  apply (ae_prod_iff_ae_ae (measurableSet_lt measurable_const normalProductNormSq_contDiff.continuous.measurable)).mpr
  filter_upwards with x
  filter_upwards [(volume : Measure ℂ).ae_ne 0] with z hz
  exact Complex.normSq_pos.mpr hz

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Localized line curvature for a general positive reference density
tends to the normal mass times the restriction integral. -/
theorem localizedReferenceDensity_productCurvature_wedge_tendsto {n : ℕ}
    (μ : Measure X) [IsAddHaarMeasure μ] {m : X × ℂ → ℝ}
    {β : X × ℂ → (X × ℂ) [⋀^Fin n]→L[ℝ] ℝ}
    (hm : ContDiff ℝ 2 m) (hβ : ContDiff ℝ 2 β) (hSupp : HasCompactSupport β)
    {a b : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 1 ≤ b)
    (hM : ∀ q, a ≤ m q ∧ m q ≤ b) (v : Fin n → X) :
    Tendsto (fun r : ℝ => ∫ q : X × ℂ,
      coordinateWedgeTwo
        (hermitianLineCurvature (fun z => localizedReferenceDensity (normalDiskCutoffScale r) (m z) (normalProductNormSq z)) q)
        (β q) (normalProductFrame v) ∂μ.prod volume)
      (𝓝[>] (0 : ℝ)) (𝓝 ((∫ x, β (x, 0) (fun i => (v i, 0)) ∂μ) * (-4 * Real.pi))) := by
  let ν := μ.prod (volume : Measure ℂ)
  let w := normalProductFrame v
  let K (δ : ℝ) := extDeriv (complexPotentialOneForm (fun z => localizedMetricLogDifference δ (m z) (normalProductNormSq z)))
  have hm₀ (q : X × ℂ) : 0 < m q := ha.trans_le (hM q).1
  have ht₀ (q : X × ℂ) : 0 ≤ normalProductNormSq q := Complex.normSq_nonneg _
  have hWeak := tendsto_integral_wedge_localizedMetricCurvature_difference ν hm normalProductNormSq_contDiff hβ hSupp
    hm₀ ht₀ ha ha₁ hb (Eventually.of_forall hM) (normalProductNormSq_ae_pos μ) w
  have hWeakR := hWeak.comp normalDiskCutoffScale_tendsto
  have hModel := scaledNormalDiskMetric_productCurvature_wedge_tendsto μ hβ.continuous hSupp v
  have hLim := hWeakR.add hModel
  rw [zero_add] at hLim
  apply hLim.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  change 0 < r at hr
  let δ := normalDiskCutoffScale r
  have hδ : 0 < δ := by unfold δ normalDiskCutoffScale; positivity
  let C := hermitianLineCurvature (fun z : X × ℂ => scaledNormalDiskMetric r hr z.2)
  have hK : Continuous (K δ) :=
    complexPotentialCurvature_continuous (localizedMetricLogDifference_contDiff hm normalProductNormSq_contDiff hm₀ ht₀ hδ)
  obtain ⟨hmDisk, hpDisk⟩ := scaledNormalDiskMetric_contDiff_pos r hr
  have hDisk : ContDiff ℝ 2 (fun z : X × ℂ => scaledNormalDiskMetric r hr z.2) :=
    (hmDisk.of_le (by simp)).comp (ContinuousLinearMap.snd ℝ X ℂ).contDiff
  have hC : Continuous C := complexPotentialCurvature_continuous (hDisk.log fun q => (hpDisk q.2).ne')
  have hIntK := integrable_coordinateWedgeTwo_of_hasCompactSupport (μ := ν) hK hβ.continuous hSupp w
  have hIntC := integrable_coordinateWedgeTwo_of_hasCompactSupport (μ := ν) hC hβ.continuous hSupp w
  change (∫ q, coordinateWedgeTwo (K δ q) (β q) w ∂ν) +
    (if h : 0 < r then ∫ q, coordinateWedgeTwo
      (hermitianLineCurvature (fun z : X × ℂ => scaledNormalDiskMetric r h z.2) q) (β q) w ∂ν else 0) = _
  rw [dite_eq_left hr, ← integral_add hIntK hIntC]
  apply integral_congr_ae
  filter_upwards with q
  have hEq := localizedReferenceDensity_curvature_sub hδ hm.contDiffAt normalProductNormSq_contDiff.contDiffAt
    (Eventually.of_forall hm₀) (Eventually.of_forall ht₀) (x := q)
  have hCe : (fun z : X × ℂ => localizedReferenceDensity δ 1 (normalProductNormSq z)) =
      fun z => scaledNormalDiskMetric r hr z.2 :=
    funext fun z => (scaledNormalDiskMetric_eq_localizedReferenceDensity r hr z.2).symm
  rw [hCe] at hEq
  have hCurv : K δ q + C q = hermitianLineCurvature
      (fun z => localizedReferenceDensity δ (m z) (normalProductNormSq z)) q := by
    change hermitianLineCurvature (fun z => localizedReferenceDensity δ (m z) (normalProductNormSq z)) q -
      C q = K δ q at hEq
    rw [← hEq, sub_add_cancel]
  change coordinateWedgeTwoLinearLeft (β q) (K δ q) w + coordinateWedgeTwoLinearLeft (β q) (C q) w =
    coordinateWedgeTwoLinearLeft (β q) (hermitianLineCurvature
      (fun z => localizedReferenceDensity δ (m z) (normalProductNormSq z)) q) w
  rw [← ContinuousAlternatingMap.add_apply, ← map_add, hCurv]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a normal coordinate chart, the localized curvature integral
against a compactly supported test form tends to its divisor restriction. -/
theorem localizedReferenceDensity_productCurvature_setIntegral_tendsto {n : ℕ}
    (μ : Measure X) [IsAddHaarMeasure μ] {m : X × ℂ → ℝ}
    {β : X × ℂ → (X × ℂ) [⋀^Fin n]→L[ℝ] ℝ} {U K : Set (X × ℂ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hm : ContDiffOn ℝ 2 m U) (hm₀ : ∀ q ∈ U, 0 < m q)
    (hβ : ContDiffOn ℝ 2 β U) (hβ₀ : ∀ q ∈ U, q ∉ K → β q = 0) (v : Fin n → X) :
    Tendsto (fun r : ℝ => ∫ q in U,
      coordinateWedgeTwo
        (hermitianLineCurvature (fun z => localizedReferenceDensity (normalDiskCutoffScale r) (m z) (normalProductNormSq z)) q)
        (β q) (normalProductFrame v) ∂μ.prod volume)
      (𝓝[>] (0 : ℝ)) (𝓝 ((∫ x in {x | (x, 0) ∈ U}, β (x, 0) (fun i => (v i, 0)) ∂μ) * (-4 * Real.pi))) := by
  classical
  let β' := U.indicator β
  obtain ⟨hβ', hSupp⟩ := contDiff_indicator_on_compactSubset hU hK hKU hβ hβ₀
  obtain ⟨m', a, b, hm', ha, ha₁, hb, hM, hNear⟩ := exists_boundedPositiveDensity_eq_near_compact hU hK hKU hm hm₀
  have hLim := localizedReferenceDensity_productCurvature_wedge_tendsto μ hm' hβ' hSupp ha ha₁ hb hM v
  let S := {x : X | (x, 0) ∈ U}
  have hS : MeasurableSet S := (hU.preimage (continuous_id.prodMk continuous_const)).measurableSet
  have hRight : (∫ x, β' (x, 0) (fun i => (v i, 0)) ∂μ) =
      ∫ x in S, β (x, 0) (fun i => (v i, 0)) ∂μ := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : (x, 0) ∈ U
    · dsimp only [β']; rw [indicator_of_mem hx, indicator_of_mem (show x ∈ S from hx)]
    · dsimp only [β']; rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ S from hx)]; rfl
  rw [hRight] at hLim
  apply hLim.congr'
  filter_upwards with r
  rw [← integral_indicator hU.measurableSet]
  apply integral_congr_ae
  filter_upwards with q
  let L (m₁ : X × ℂ → ℝ) := hermitianLineCurvature
    (fun z => localizedReferenceDensity (normalDiskCutoffScale r) (m₁ z) (normalProductNormSq z))
  let w := normalProductFrame v
  change coordinateWedgeTwo (L m' q) (U.indicator β q) w =
    U.indicator (fun z => coordinateWedgeTwo (L m z) (β z) w) q
  by_cases hq : q ∈ U
  · rw [indicator_of_mem hq, indicator_of_mem hq]
    by_cases hqK : q ∈ K
    · have hSame : L m q = L m' q := hermitianLineCurvature_congr ((hNear q hqK).mono
        fun y hY => congrArg (fun ξ => localizedReferenceDensity (normalDiskCutoffScale r) ξ (normalProductNormSq y)) hY)
      rw [hSame]
    · rw [hβ₀ q hq hqK]
      change coordinateWedgeTwoLinearRight _ 0 w = coordinateWedgeTwoLinearRight _ 0 w
      rw [_root_.map_zero, _root_.map_zero]
  · rw [indicator_of_notMem hq, indicator_of_notMem hq]
    change coordinateWedgeTwoLinearRight _ 0 w = 0
    rw [_root_.map_zero]
    rfl

end

end Uniruledness.AbelianCover
