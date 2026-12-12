import Mathlib.Analysis.SpecialFunctions.SmoothTransition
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

private theorem chartLineSectionNormSq_transition (i j : I) (p : M)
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
