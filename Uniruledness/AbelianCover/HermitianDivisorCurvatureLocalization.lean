import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Uniruledness.AbelianCover.HermitianLineDeRhamClass

/-!
# Localizing the curvature of a holomorphic line near a section's zero set
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {M E I : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

variable {c : I → OpenPartialHomeomorph M E} {g : I → I → E → ℂ}

/-- A holomorphic section in local frames of a line, with the
coefficients transforming inversely to the frames. -/
structure ChartHolomorphicLineSection (c : I → OpenPartialHomeomorph M E) (g : I → I → E → ℂ) where
  coefficient : I → E → ℂ
  analyticAt : ∀ i x, x ∈ (c i).target → AnalyticAt ℂ (coefficient i) x
  transition : ∀ i j p, p ∈ (c i).source → p ∈ (c j).source →
    coefficient j (c j p) = g i j (c i p) * coefficient i (c i p)

variable (m : ChartHermitianLineMetric c g) (s : ChartHolomorphicLineSection c g)

/-- The squared Hermitian norm of a local coefficient of the global section. -/
def chartLineSectionNormSq (i : I) (x : E) : ℝ := m.density i x * Complex.normSq (s.coefficient i x)

/-- The squared norm of a section is independent of the chosen local frame. -/
theorem chartLineSectionNormSq_transition (i j : I) (p : M)
    (hi : p ∈ (c i).source) (hj : p ∈ (c j).source) :
    chartLineSectionNormSq m s i (c i p) = chartLineSectionNormSq m s j (c j p) := by
  unfold chartLineSectionNormSq
  rw [m.transition i j p hi hj, s.transition i j p hi hj, map_mul, mul_assoc]

private theorem chartLineSectionNormSq_smooth (i : I) :
    ContDiffOn ℝ ∞ (chartLineSectionNormSq m s i) (c i).target := by
  refine (m.smooth i).mul ?_
  have hS : ContDiffOn ℝ ∞ (s.coefficient i) (c i).target := by
    intro x hx
    have hA : ContDiffAt ℂ ∞ (s.coefficient i) x := (s.analyticAt i x hx).contDiffAt
    exact (hA.restrict_scalars ℝ).contDiffWithinAt
  have hRe : ContDiffOn ℝ ∞ (fun x => (s.coefficient i x).re) (c i).target :=
    Complex.reCLM.contDiff.comp_contDiffOn hS
  have hIm : ContDiffOn ℝ ∞ (fun x => (s.coefficient i x).im) (c i).target :=
    Complex.imCLM.contDiff.comp_contDiffOn hS
  exact (hRe.mul hRe).add (hIm.mul hIm)

private def positiveSectionCutoff (δ t : ℝ) : ℝ := t + δ * Real.smoothTransition (1 - t / δ)

private theorem positiveSectionCutoff_smooth (δ : ℝ) : ContDiff ℝ ∞ (positiveSectionCutoff δ) :=
  contDiff_id.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const δ))))

private theorem positiveSectionCutoff_pos {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    0 < positiveSectionCutoff δ t := by
  rcases ht.eq_or_lt with rfl | hT
  · simpa [positiveSectionCutoff] using hδ
  · exact add_pos_of_pos_of_nonneg hT (mul_nonneg hδ.le (Real.smoothTransition.nonneg _))

private theorem positiveSectionCutoff_eq_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) :
    positiveSectionCutoff δ t = t := by
  have h : 1 - t / δ ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hδ).mpr (by simpa using ht))
  rw [positiveSectionCutoff, Real.smoothTransition.zero_of_nonpos h, mul_zero, add_zero]

private theorem positiveSectionCutoff_scale {r δ t : ℝ} (hr : r ≠ 0) :
    positiveSectionCutoff (r * δ) (r * t) = r * positiveSectionCutoff δ t := by
  unfold positiveSectionCutoff
  rw [mul_div_mul_left _ _ hr, mul_add, mul_assoc]

private theorem positiveSectionCutoff_bounds {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    let c := min (1 / 3 : ℝ) (Real.smoothTransition (1 / 2) / 2)
    c * (t + δ) ≤ positiveSectionCutoff δ t ∧ positiveSectionCutoff δ t ≤ t + δ := by
  let c := min (1 / 3 : ℝ) (Real.smoothTransition (1 / 2) / 2)
  have hc : c ≤ 1 / 3 := min_le_left _ _
  refine ⟨?_, add_le_add_right (mul_le_of_le_one_right hδ.le (Real.smoothTransition.le_one _)) t⟩
  rcases le_or_gt (δ / 2) t with h | h
  · calc
      c * (t + δ) ≤ (1 / 3) * (t + δ) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ t := by linarith
      _ ≤ positiveSectionCutoff δ t :=
        le_add_of_nonneg_right (mul_nonneg hδ.le (Real.smoothTransition.nonneg _))
  · have hHalf : (1 / 2 : ℝ) ≤ 1 - t / δ := by
      have hDiv : t / δ < (1 / 2 : ℝ) := (div_lt_iff₀ hδ).mpr (by linarith)
      linarith
    let s := Real.smoothTransition (1 / 2)
    have hs : 0 ≤ s := Real.smoothTransition.nonneg _
    calc
      c * (t + δ) ≤ (s / 2) * (t + δ) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (s / 2) * (2 * δ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = δ * s := by ring
      _ ≤ δ * Real.smoothTransition (1 - t / δ) :=
        mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone hHalf) hδ.le
      _ ≤ positiveSectionCutoff δ t := le_add_of_nonneg_left ht

/-- The local density of the rescaled metric as a function of the
reference density and squared absolute value of the section coefficient. -/
def localizedReferenceDensity (δ m t : ℝ) : ℝ :=
  m / positiveSectionCutoff δ (m * t)

/-- The localized reference density is positive on its smooth domain. -/
theorem localizedReferenceDensity_pos {δ m t : ℝ} (hδ : 0 < δ) (hm : 0 < m) (ht : 0 ≤ t) :
    0 < localizedReferenceDensity δ m t :=
  div_pos hm (positiveSectionCutoff_pos hδ (mul_nonneg hm.le ht))

/-- Rescaling the section and inversely changing the reference density
preserves the cutoff parameter and changes the localized density by
the same frame norm. -/
theorem localizedReferenceDensity_frameChange {δ m t u : ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (ht : 0 ≤ t) (hu : 0 < u) :
    localizedReferenceDensity δ m t = localizedReferenceDensity δ (m / u) (t * u) * u := by
  have hProd : m / u * (t * u) = m * t := by field_simp
  have hC := positiveSectionCutoff_pos hδ (mul_nonneg hm.le ht)
  unfold localizedReferenceDensity
  rw [hProd]
  field_simp

/-- The local density is twice smooth when its reference density is
positive and smooth and the squared coefficient is nonnegative. -/
theorem localizedReferenceDensity_contDiffAt {m t : E → ℝ} {x : E} {δ : ℝ}
    (hδ : 0 < δ) (hm : ContDiffAt ℝ 2 m x) (ht : ContDiffAt ℝ 2 t x)
    (hm₀ : 0 < m x) (ht₀ : 0 ≤ t x) :
    ContDiffAt ℝ 2 (fun z => localizedReferenceDensity δ (m z) (t z)) x :=
  hm.div (((positiveSectionCutoff_smooth δ).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt.comp x (hm.mul ht))
    (positiveSectionCutoff_pos hδ (mul_nonneg hm₀.le ht₀)).ne'

/-- The difference of localized logarithmic densities for a positive
reference density and the constant reference density. -/
def localizedMetricLogDifference (δ m t : ℝ) : ℝ :=
  Real.log (m * positiveSectionCutoff δ t / positiveSectionCutoff δ (m * t))

/-- The logarithmic difference can be integrated against measurable test functions. -/
theorem measurable_localizedMetricLogDifference {X : Type*} [MeasurableSpace X]
    (δ : ℝ) {m t : X → ℝ} (hm : Measurable m) (ht : Measurable t) :
    Measurable (fun x => localizedMetricLogDifference δ (m x) (t x)) := by
  have hCut : Measurable (positiveSectionCutoff δ) := (positiveSectionCutoff_smooth δ).continuous.measurable
  exact Real.measurable_log.comp ((hm.mul (hCut.comp ht)).div (hCut.comp (hm.mul ht)))

/-- For a positive cutoff the logarithmic difference is as smooth as
the reference density and squared normal coordinate. -/
theorem localizedMetricLogDifference_contDiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m t : X → ℝ} (hm : ContDiff ℝ 2 m) (ht : ContDiff ℝ 2 t)
    (hm₀ : ∀ x, 0 < m x) (ht₀ : ∀ x, 0 ≤ t x) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 2 (fun x => localizedMetricLogDifference δ (m x) (t x)) := by
  have hCut := (positiveSectionCutoff_smooth δ).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hD (x : X) : 0 < positiveSectionCutoff δ (m x * t x) :=
    positiveSectionCutoff_pos hδ (mul_nonneg (hm₀ x).le (ht₀ x))
  have h := (hm.mul (hCut.comp ht)).div (hCut.comp (hm.mul ht)) (fun x => (hD x).ne')
  exact h.log (fun x => (div_pos (mul_pos (hm₀ x) (positiveSectionCutoff_pos hδ (ht₀ x))) (hD x)).ne')

/-- The potential given by the logarithmic difference represents
the curvature difference of the two rescaled reference metrics. -/
theorem localizedReferenceDensity_curvature_sub {m t : E → ℝ} {x : E} {δ : ℝ}
    (hδ : 0 < δ) (hm : ContDiffAt ℝ 2 m x) (ht : ContDiffAt ℝ 2 t x)
    (hm₀ : ∀ᶠ z in 𝓝 x, 0 < m z) (ht₀ : ∀ᶠ z in 𝓝 x, 0 ≤ t z) :
    hermitianLineCurvature (fun z => localizedReferenceDensity δ (m z) (t z)) x -
      hermitianLineCurvature (fun z => localizedReferenceDensity δ 1 (t z)) x =
      extDeriv (complexPotentialOneForm (fun z => localizedMetricLogDifference δ (m z) (t z))) x := by
  let L (z : E) := Real.log (localizedReferenceDensity δ (m z) (t z))
  let U (z : E) := Real.log (localizedReferenceDensity δ 1 (t z))
  have hNear : (fun z => L z + (-1 : ℝ) * U z) =ᶠ[𝓝 x]
      (fun z => localizedMetricLogDifference δ (m z) (t z)) := by
    filter_upwards [hm₀, ht₀] with z hz htZ
    have hC := (positiveSectionCutoff_pos hδ htZ).ne'
    have hD := (positiveSectionCutoff_pos hδ (mul_nonneg hz.le htZ)).ne'
    unfold L U localizedMetricLogDifference localizedReferenceDensity
    simp only [one_mul]
    rw [Real.log_div hz.ne' hD, Real.log_div one_ne_zero hC,
      Real.log_div (mul_ne_zero hz.ne' hC) hD, Real.log_mul hz.ne' hC, Real.log_one]
    ring
  have hCt (f : E → ℝ) (hf : ContDiffAt ℝ 2 f x) :
      ContDiffAt ℝ 2 (positiveSectionCutoff δ ∘ f) x :=
    ((positiveSectionCutoff_smooth δ).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt.comp x hf
  have htX : 0 ≤ t x := ht₀.self_of_nhds
  have hM : 0 < m x := hm₀.self_of_nhds
  have hD := (positiveSectionCutoff_pos hδ (mul_nonneg hM.le htX)).ne'
  have hC := (positiveSectionCutoff_pos hδ htX).ne'
  have hL : ContDiffAt ℝ 2 L x :=
    (hm.div (hCt _ (hm.mul ht)) hD).log (div_ne_zero hM.ne' hD)
  have hU : ContDiffAt ℝ 2 U x := by
    change ContDiffAt ℝ 2 (fun z => Real.log (1 / positiveSectionCutoff δ (1 * t z))) x
    simp only [one_mul]
    exact (contDiffAt_const.div (hCt _ ht) hC).log (div_ne_zero one_ne_zero hC)
  have hConj : complexPotentialOneForm (fun z => L z + (-1 : ℝ) * U z) =ᶠ[𝓝 x]
      complexPotentialOneForm (fun z => localizedMetricLogDifference δ (m z) (t z)) := by
    filter_upwards [hNear.fderiv (𝕜 := ℝ)] with z hZ
    simp only [complexPotentialOneForm, hZ]
  rw [← hConj.extDeriv_eq, extDeriv_complexPotentialOneForm_add hL (contDiffAt_const.mul hU),
    extDeriv_complexPotentialOneForm_const_mul (-1) hU, neg_one_smul]
  rfl

/-- Away from the normal zero, sufficiently small cutoffs give the
same logarithmic density for either reference metric. -/
theorem localizedMetricLogDifference_eq_zero {δ m t : ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (ht : 0 < t) (h₁ : δ ≤ t) (h₂ : δ ≤ m * t) :
    localizedMetricLogDifference δ m t = 0 := by
  rw [localizedMetricLogDifference, positiveSectionCutoff_eq_of_le hδ h₁,
    positiveSectionCutoff_eq_of_le hδ h₂, div_self (mul_pos hm ht).ne', Real.log_one]

/-- The logarithmic density difference stays uniformly bounded as the
localization cutoff shrinks, when the reference density is bounded
above and away from zero. -/
theorem localizedMetricLogDifference_bounded {a b : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 1 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {δ m t : ℝ}, 0 < δ → a ≤ m → m ≤ b → 0 ≤ t →
      ‖localizedMetricLogDifference δ m t‖ ≤ B := by
  let c := min (1 / 3 : ℝ) (Real.smoothTransition (1 / 2) / 2)
  have hc : 0 < c := lt_min (by norm_num)
    (div_pos (Real.smoothTransition.pos_of_pos (by norm_num)) (by norm_num))
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  let L := a * c / b
  let U := b / (c * a)
  refine ⟨max ‖Real.log L‖ ‖Real.log U‖, (norm_nonneg _).trans (le_max_left _ _), ?_⟩
  intro δ m t hδ hm hmb ht
  have hm₀ : 0 < m := ha.trans_le hm
  have htδ : 0 < t + δ := add_pos_of_nonneg_of_pos ht hδ
  have hD : 0 < positiveSectionCutoff δ (m * t) := positiveSectionCutoff_pos hδ (mul_nonneg hm₀.le ht)
  have hN : 0 < m * positiveSectionCutoff δ t := mul_pos hm₀ (positiveSectionCutoff_pos hδ ht)
  have hT := positiveSectionCutoff_bounds hδ ht
  have hM := positiveSectionCutoff_bounds hδ (mul_nonneg hm₀.le ht)
  have hLowerD : (c * a) * (t + δ) ≤ positiveSectionCutoff δ (m * t) := by
    rw [mul_assoc]
    apply le_trans _ hM.1
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hm ht) (mul_le_of_le_one_left hδ.le ha₁)
  have hUpperD : positiveSectionCutoff δ (m * t) ≤ b * (t + δ) := by
    apply le_trans hM.2
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hmb ht) (le_mul_of_one_le_left hδ.le hb)
  have hLower : L ≤ m * positiveSectionCutoff δ t / positiveSectionCutoff δ (m * t) := by
    apply (le_div_iff₀ hD).mpr
    calc
      L * positiveSectionCutoff δ (m * t) ≤ L * (b * (t + δ)) :=
        mul_le_mul_of_nonneg_left hUpperD (by positivity)
      _ = a * (c * (t + δ)) := by dsimp [L]; field_simp <;> ring
      _ ≤ m * positiveSectionCutoff δ t := mul_le_mul hm hT.1 (by positivity) hm₀.le
  have hUpper : m * positiveSectionCutoff δ t / positiveSectionCutoff δ (m * t) ≤ U := by
    apply (div_le_iff₀ hD).mpr
    calc
      m * positiveSectionCutoff δ t ≤ b * (t + δ) :=
        mul_le_mul hmb hT.2 (positiveSectionCutoff_pos hδ ht).le hb₀.le
      _ = U * ((c * a) * (t + δ)) := by dsimp [U]; field_simp <;> ring
      _ ≤ U * positiveSectionCutoff δ (m * t) := mul_le_mul_of_nonneg_left hLowerD (by positivity)
  rw [localizedMetricLogDifference, Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · have hLog : -‖Real.log L‖ ≤ Real.log L := by
      simpa only [Real.norm_eq_abs] using neg_abs_le (Real.log L)
    exact (neg_le_neg (le_max_left _ _)).trans (hLog.trans (Real.log_le_log (by positivity) hLower))
  · have hLog : Real.log U ≤ ‖Real.log U‖ := by
      simpa only [Real.norm_eq_abs] using le_abs_self (Real.log U)
    exact (Real.log_le_log (div_pos hN hD) hUpper).trans (hLog.trans (le_max_right _ _))

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Rescale the metric so that its curvature vanishes outside a
chosen small-norm neighborhood of a section's zeros. -/
def ChartHermitianLineMetric.localizeAtSection (δ : ℝ) (hδ : 0 < δ) : ChartHermitianLineMetric c g where
  density i x := m.density i x / positiveSectionCutoff δ (chartLineSectionNormSq m s i x)
  smooth i := by
    refine (m.smooth i).div ((positiveSectionCutoff_smooth δ).comp_contDiffOn (chartLineSectionNormSq_smooth m s i)) ?_
    intro x hx
    exact (positiveSectionCutoff_pos hδ (mul_nonneg (m.positive i x hx).le (Complex.normSq_nonneg _))).ne'
  positive i x hx :=
    div_pos (m.positive i x hx)
      (positiveSectionCutoff_pos hδ (mul_nonneg (m.positive i x hx).le (Complex.normSq_nonneg _)))
  transition i j p hi hj := by
    rw [chartLineSectionNormSq_transition m s i j p hi hj, m.transition i j p hi hj, mul_div_right_comm]

/-- Scaling the cutoff and the squared coefficient by the same
positive factor divides the localized density by that factor. -/
theorem localizedSectionDensity_scale {r δ t : ℝ} (hr : r ≠ 0) :
    1 / positiveSectionCutoff (r * δ) (r * t) = r⁻¹ * (1 / positiveSectionCutoff δ t) := by
  rw [positiveSectionCutoff_scale hr]
  simp [one_div, mul_inv_rev, mul_comm]

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rescaled metric has zero curvature wherever the section
norm exceeds the cutoff. -/
theorem chartHermitianLineMetric_localized_curvature_zero {δ : ℝ} (hδ : 0 < δ)
    (i : I) (x : E) (hx : x ∈ (c i).target) (hLarge : δ < chartLineSectionNormSq m s i x) :
    hermitianLineCurvature ((m.localizeAtSection s δ hδ).density i) x = 0 := by
  let N := chartLineSectionNormSq m s i
  let f := s.coefficient i
  have hCont : ContinuousAt N x :=
    ((chartLineSectionNormSq_smooth m s i).continuousOn).continuousAt ((c i).open_target.mem_nhds hx)
  have hLarge' : ∀ᶠ y in 𝓝 x, δ < N y := hCont.eventually (isOpen_Ioi.eventually_mem hLarge)
  have hNear : (m.localizeAtSection s δ hδ).density i =ᶠ[𝓝 x] fun y => Complex.normSq ((f y)⁻¹) := by
    filter_upwards [(c i).open_target.eventually_mem hx, hLarge'] with y hy hY
    have hm := (m.positive i y hy).ne'
    have hN : Complex.normSq (f y) ≠ 0 := by
      intro hZ
      change δ < m.density i y * Complex.normSq (f y) at hY
      simp only [hZ, mul_zero] at hY
      exact hδ.not_gt hY
    change m.density i y / positiveSectionCutoff δ (N y) = Complex.normSq ((f y)⁻¹)
    rw [positiveSectionCutoff_eq_of_le hδ hY.le, map_inv₀]
    change m.density i y / (m.density i y * Complex.normSq (f y)) = (Complex.normSq (f y))⁻¹
    field_simp [hm, hN]
  have hf₀ : f x ≠ 0 := by
    intro hZ
    change δ < m.density i x * Complex.normSq (f x) at hLarge
    simp only [hZ, map_zero, mul_zero] at hLarge
    exact hδ.not_gt hLarge
  have hf := (s.analyticAt i x hx).inv hf₀
  have hFrame :
      hermitianLineCurvature (fun y => (1 : ℝ) * Complex.normSq ((f y)⁻¹)) x =
        hermitianLineCurvature (fun _ : E => 1) x :=
    hermitianCurvature_eq_of_holomorphic_frame_change contDiffAt_const zero_lt_one hf (inv_ne_zero hf₀)
  have hZero : hermitianLineCurvature (fun _ : E => 1) x = 0 := by
    simpa only [zpow_zero, Int.cast_zero, zero_smul] using
      hermitianLineCurvature_zpow (m := fun _ : E => 1) (x := x) contDiffAt_const zero_lt_one 0
  have hSimplified : hermitianLineCurvature (fun y => Complex.normSq ((f y)⁻¹)) x =
      hermitianLineCurvature (fun _ : E => 1) x := by
    simpa only [one_mul] using hFrame
  exact (hermitianLineCurvature_congr hNear).trans (hSimplified.trans hZero)

/-- The squared section norm as a globally defined real function,
computed in any chart selected at each point. -/
def lineSectionNormSq (chooseChart : M → I) (p : M) : ℝ :=
  chartLineSectionNormSq m s (chooseChart p) ((c (chooseChart p)) p)

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The global squared section norm is continuous. -/
theorem lineSectionNormSq_continuous (chooseChart : M → I) (hChoose : ∀ p, p ∈ (c (chooseChart p)).source) :
    Continuous (lineSectionNormSq m s chooseChart) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let i := chooseChart p
  let f := chartLineSectionNormSq m s i
  have hp : p ∈ (c i).source := hChoose p
  have hF : ContinuousAt f (c i p) := (chartLineSectionNormSq_smooth m s i).continuousOn.continuousAt
    ((c i).open_target.mem_nhds ((c i).map_source hp))
  have hLocal : ContinuousAt (f ∘ (c i)) p := hF.comp ((c i).continuousAt hp)
  apply hLocal.congr_of_eventuallyEq
  filter_upwards [(c i).open_source.eventually_mem hp] with q hq
  exact chartLineSectionNormSq_transition m s (chooseChart q) i q (hChoose q) hq

/-- On a compact set disjoint from the zeros of a section, the
localized curvature is identically zero for all sufficiently small
positive cutoffs. -/
theorem chartHermitianLineMetric_localized_curvature_zero_on_compact
    {K : Set M} (hK : IsCompact K) (chooseChart : M → I)
    (hChoose : ∀ q, q ∈ (c (chooseChart q)).source)
    (hNoZero : ∀ q ∈ K, s.coefficient (chooseChart q) ((c (chooseChart q)) q) ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ < b →
      ∀ i x, x ∈ (c i).target → (c i).symm x ∈ K →
        hermitianLineCurvature ((m.localizeAtSection s δ hδ).density i) x = 0 := by
  let N := lineSectionNormSq m s chooseChart
  have hCont : Continuous N := lineSectionNormSq_continuous m s chooseChart hChoose
  by_cases hNonempty : K.Nonempty
  · obtain ⟨q, hq, hMin⟩ := hK.exists_isMinOn hNonempty hCont.continuousOn
    have hPos : 0 < N q := mul_pos (m.positive (chooseChart q) _ ((c (chooseChart q)).map_source (hChoose q)))
      (Complex.normSq_pos.mpr (hNoZero q hq))
    refine ⟨N q, hPos, fun δ hδ hLt i x hx hX => ?_⟩
    apply chartHermitianLineMetric_localized_curvature_zero m s hδ i x hx
    let u := (c i).symm x
    have hEq := chartLineSectionNormSq_transition m s i (chooseChart u) u ((c i).map_target hx) (hChoose u)
    rw [show c i u = x from (c i).right_inv hx] at hEq
    exact hEq ▸ hLt.trans_le (hMin hX)
  · refine ⟨1, zero_lt_one, fun _ _ _ _ _ _ h => ?_⟩
    exact (hNonempty ⟨_, h⟩).elim

variable {g' : I → I → E → ℂ}

include m in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a compact manifold, sections with disjoint zero sets admit
Hermitian curvature representatives with disjoint supports. -/
theorem chartHermitianLineMetric_disjoint_sections_localize [CompactSpace M] [Nonempty M]
    (n : ChartHermitianLineMetric c g') (t : ChartHolomorphicLineSection c g')
    (chooseChart : M → I) (hChoose : ∀ p, p ∈ (c (chooseChart p)).source)
    (hDisjoint : ∀ p, s.coefficient (chooseChart p) ((c (chooseChart p)) p) ≠ 0 ∨
      t.coefficient (chooseChart p) ((c (chooseChart p)) p) ≠ 0) :
    ∃ (m' : ChartHermitianLineMetric c g) (n' : ChartHermitianLineMetric c g'),
      ∀ i x, x ∈ (c i).target →
        hermitianLineCurvature (m'.density i) x = 0 ∨ hermitianLineCurvature (n'.density i) x = 0 := by
  let f := lineSectionNormSq m s chooseChart
  let k := lineSectionNormSq n t chooseChart
  let F (p : M) := max (f p) (k p)
  have hCont : Continuous F :=
    (lineSectionNormSq_continuous m s chooseChart hChoose).max (lineSectionNormSq_continuous n t chooseChart hChoose)
  have hPos (p : M) : 0 < F p := by
    have hp := (c (chooseChart p)).map_source (hChoose p)
    rcases hDisjoint p with h | h
    · exact (mul_pos (m.positive _ _ hp) (Complex.normSq_pos.mpr h)).trans_le (le_max_left _ _)
    · exact (mul_pos (n.positive _ _ hp) (Complex.normSq_pos.mpr h)).trans_le (le_max_right _ _)
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (Set.univ : Set M).Nonempty) hCont.continuousOn
  let δ := F p / 2
  have hδ : 0 < δ := div_pos (hPos p) (by norm_num)
  have hLt (q : M) : δ < F q := (half_lt_self (hPos p)).trans_le (hp (mem_univ q))
  refine ⟨m.localizeAtSection s δ hδ, n.localizeAtSection t δ hδ, fun i x hx => ?_⟩
  let q := (c i).symm x
  have hSource : q ∈ (c i).source := (c i).map_target hx
  have hAt : c i q = x := (c i).right_inv hx
  have hS := chartLineSectionNormSq_transition m s i (chooseChart q) q hSource (hChoose q)
  have hT := chartLineSectionNormSq_transition n t i (chooseChart q) q hSource (hChoose q)
  rw [hAt] at hS hT
  have hBound : δ < max (chartLineSectionNormSq m s i x) (chartLineSectionNormSq n t i x) := by
    rw [hS, hT]
    exact hLt q
  rcases lt_max_iff.mp hBound with h | h
  · exact Or.inl (chartHermitianLineMetric_localized_curvature_zero m s hδ i x hx h)
  · exact Or.inr (chartHermitianLineMetric_localized_curvature_zero n t hδ i x hx h)

end

end Uniruledness.AbelianCover
