import Uniruledness.AbelianCover.HermitianDivisorCurvatureLocalization
import Uniruledness.AbelianCover.HermitianDivisorNormalDisk
import Uniruledness.AbelianCover.NormalCoordinateIntegralLimit

/-!
# A supported Hermitian curvature density in a divisor's normal coordinate
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

private abbrev c (_ : Unit) := OpenPartialHomeomorph.refl ℂ
private abbrev g (_ _ : Unit) (_ : ℂ) : ℂ := 1

private def referenceMetric : ChartHermitianLineMetric c g where
  density := fun _ _ => 1
  smooth := fun _ => contDiffOn_const
  positive := fun _ _ _ => zero_lt_one
  transition := fun _ _ _ _ _ => by simp [g]

private def normalCoordinate : ChartHolomorphicLineSection c g where
  coefficient := fun _ z => z
  analyticAt := fun _ _ _ => analyticAt_id
  transition := fun _ _ _ _ _ => by simp [c, g]

private def normalMetric : ChartHermitianLineMetric c g :=
  referenceMetric.localizeAtSection normalCoordinate (1 / 2) (by norm_num)

/-- The curvature coefficient of a localized metric in the complex
normal coordinate, with the usual real oriented basis. -/
def hermitianNormalDiskCurvature (z : ℂ) : ℝ :=
  hermitianLineCurvature (normalMetric.density ()) z ![(1 : ℂ), Complex.I]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The model curvature density is supported inside the unit disk. -/
theorem hermitianNormalDiskCurvature_eq_zero_of_notMem (z : ℂ) (hz : z ∉ ball (0 : ℂ) 1) :
    hermitianNormalDiskCurvature z = 0 := by
  have hL : 1 ≤ ‖z‖ := by
    simpa only [mem_ball, dist_zero_right, not_lt] using hz
  have hN : (1 / 2 : ℝ) < chartLineSectionNormSq referenceMetric normalCoordinate () z := by
    change (1 / 2 : ℝ) < 1 * Complex.normSq z
    rw [one_mul, Complex.normSq_eq_norm_sq]
    nlinarith
  have hZ := chartHermitianLineMetric_localized_curvature_zero referenceMetric normalCoordinate
    (show 0 < (1 / 2 : ℝ) by norm_num) () z (by simp [c]) hN
  unfold hermitianNormalDiskCurvature normalMetric
  rw [hZ]
  rfl

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalMetric_log_contDiff : ContDiff ℝ 2 (fun z => Real.log (normalMetric.density () z)) := by
  have hm : ContDiff ℝ ∞ (normalMetric.density ()) :=
    contDiffOn_univ.mp (normalMetric.smooth ())
  exact (hm.of_le (by simp)).log (fun z => (normalMetric.positive () z (by simp [c])).ne')

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The supported normal curvature density is continuous. -/
theorem hermitianNormalDiskCurvature_continuous : Continuous hermitianNormalDiskCurvature := by
  let f (z : ℂ) := Real.log (normalMetric.density () z)
  have hf : ContDiff ℝ 2 f := normalMetric_log_contDiff
  have hD : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv one_ne_zero
  have hEq : hermitianNormalDiskCurvature =
      fun z => fderiv ℝ (fderiv ℝ f) z Complex.I (Complex.I • (1 : ℂ)) -
        fderiv ℝ (fderiv ℝ f) z 1 (Complex.I • Complex.I) := by
    funext z
    exact extDeriv_complexPotentialOneForm_apply hf.contDiffAt 1 Complex.I
  rw [hEq]
  exact ((hD.clm_apply continuous_const).clm_apply continuous_const).sub
    ((hD.clm_apply continuous_const).clm_apply continuous_const)

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The supported normal curvature density is integrable on the plane. -/
theorem hermitianNormalDiskCurvature_integrable : Integrable hermitianNormalDiskCurvature := by
  let K := closedBall (0 : ℂ) 1
  have hInt : IntegrableOn hermitianNormalDiskCurvature K :=
    hermitianNormalDiskCurvature_continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hK : Function.support hermitianNormalDiskCurvature ⊆ K := by
    intro z hz
    by_contra hZ
    exact hz (hermitianNormalDiskCurvature_eq_zero_of_notMem z (fun h => hZ (ball_subset_closedBall h)))
  exact (integrableOn_iff_integrable_of_support_subset hK).mp hInt

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The localized model has real curvature mass (-4\pi), so division
by (-4\pi) gives unit mass in the normal direction. -/
theorem hermitianNormalDiskCurvature_integral : (∫ z, hermitianNormalDiskCurvature z) = -4 * Real.pi := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hermitianNormalDiskCurvature_eq_zero_of_notMem]
  change (∫ z in ball (0 : ℂ) 1, hermitianLineCurvature (normalMetric.density ()) z ![(1 : ℂ), Complex.I]) = _
  apply hermitianLineCurvature_unitDisk_eq_neg_four_pi
  · exact (contDiffOn_univ.mp (normalMetric.smooth ())).of_le (by simp)
  · exact fun z => normalMetric.positive () z (by simp [c])
  · intro z hz
    have hZ : (1 / 2 : ℝ) < Complex.normSq z := by
      have hN : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
      rw [Complex.normSq_eq_norm_sq, hN, one_pow]
      norm_num
    have hC : Continuous Complex.normSq := Complex.continuous_normSq
    have hN : Complex.normSq z ∈ Ioi (1 / 2 : ℝ) := hZ
    filter_upwards [hC.continuousAt.eventually (isOpen_Ioi.eventually_mem hN)] with w hw
    change 1 / (1 * Complex.normSq w + (1 / 2 : ℝ) * Real.smoothTransition (1 - 1 * Complex.normSq w / (1 / 2))) = _
    simp only [one_mul]
    have hNonpos : 1 - Complex.normSq w / (1 / 2 : ℝ) ≤ 0 := by
      change (1 / 2 : ℝ) < Complex.normSq w at hw
      linarith
    rw [Real.smoothTransition.zero_of_nonpos hNonpos, mul_zero, add_zero, one_div]

/-- Integrating the localized normal curvature against a bounded
continuous test function converges to its mass times restriction to the
zero section. -/
theorem hermitianNormalDiskCurvature_tendsto_dilation
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (φ : X × ℂ → ℝ) (hφ : Continuous φ)
    (C : ℝ) (hC : ∀ q, ‖φ q‖ ≤ C) :
    Tendsto (fun r : ℝ => ∫ q : X × ℂ,
      φ q * ((r ^ 2)⁻¹ * hermitianNormalDiskCurvature (r⁻¹ • q.2)) ∂μ.prod volume)
      (𝓝[>] (0 : ℝ)) (𝓝 ((∫ x, φ (x, 0) ∂μ) * (-4 * Real.pi))) := by
  simpa only [hermitianNormalDiskCurvature_integral] using
    tendsto_normalCoordinate_dilatedDensity μ volume hermitianNormalDiskCurvature
      hermitianNormalDiskCurvature_integrable φ hφ C hC

end

end Uniruledness.AbelianCover
