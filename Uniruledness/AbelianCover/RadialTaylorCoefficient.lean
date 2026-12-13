import Uniruledness.AbelianCover.ComplexCoordinateRegularity
import Uniruledness.AbelianCover.ComplexParametricCircleIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Taylor coefficients obtained by restricting to complex lines
-/

namespace Uniruledness.AbelianCover

open Complex Filter Metric Set
open scoped Interval
open scoped ContDiff NNReal

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℂ

variable {n : ℕ} {f : V n → ℂ} {R : ℝ}

private def coefficientAt (f : V n → ℂ) (r : ℝ) (j : ℕ) (x : V n) : ℂ :=
  cauchyPowerSeries (fun z : ℂ => f (z • x)) 0 r j (fun _ => 1)

/-- The (j)th radial Taylor term is obtained by a Cauchy contour small
enough that the complex line stays inside the original ball. -/
def radialTaylorCoefficient (f : V n → ℂ) (R : ℝ) (j : ℕ) (x : V n) : ℂ :=
  coefficientAt f (R / (2 * (‖x‖ + 1))) j x

private theorem sphereRadius_lt_of_closedBall (r : ℝ) (x : V n)
    (hr : r * ‖x‖ < R) {z : ℂ} (hz : z ∈ closedBall 0 r) :
    z • x ∈ ball 0 R := by
  rw [mem_ball_zero_iff, norm_smul]
  exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) (norm_nonneg x)).trans_lt hr

private theorem radialSlice_hasFPowerSeriesOnBall
    (hf : DifferentiableOn ℂ f (ball 0 R)) {r : ℝ≥0} (hr : 0 < r)
    (x : V n) (hxr : (r : ℝ) * ‖x‖ < R) :
    HasFPowerSeriesOnBall (fun z : ℂ => f (z • x))
      (cauchyPowerSeries (fun z : ℂ => f (z • x)) 0 r) 0 r := by
  apply DifferentiableOn.hasFPowerSeriesOnBall _ hr
  have hLin : Differentiable ℂ (fun z : ℂ => z • x) := by fun_prop
  exact hf.comp hLin.differentiableOn
    (fun _ hz => sphereRadius_lt_of_closedBall _ x hxr hz)

private theorem radialTaylorRadius_conditions (hR : 0 < R) (x : V n) :
    0 < R / (2 * (‖x‖ + 1)) ∧ R / (2 * (‖x‖ + 1)) * ‖x‖ < R := by
  refine ⟨by positivity, ?_⟩
  have hD : 0 < 2 * (‖x‖ + 1) := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
  nlinarith [norm_nonneg x]

private theorem coefficient_eq_at_radius (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) {r : ℝ} (hr : 0 < r)
    (j : ℕ) (x : V n) (hxr : r * ‖x‖ < R) :
    radialTaylorCoefficient f R j x = coefficientAt f r j x := by
  let s := R / (2 * (‖x‖ + 1))
  have hs := radialTaylorRadius_conditions hR x
  let r₀ : ℝ≥0 := ⟨r, hr.le⟩
  let s₀ : ℝ≥0 := ⟨s, hs.1.le⟩
  have hp := radialSlice_hasFPowerSeriesOnBall hf (r := s₀) hs.1 x hs.2
  have hq := radialSlice_hasFPowerSeriesOnBall hf (r := r₀) hr x hxr
  have he := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries hq.hasFPowerSeriesAt
  exact congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p j (fun _ => 1)) he

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem coefficientAt_differentiableOn
    (hf : DifferentiableOn ℂ f (ball 0 R)) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    DifferentiableOn ℂ (coefficientAt f r j) {x : V n | r * ‖x‖ < R} := by
  let B : Set (V n) := {x | r * ‖x‖ < R}
  have hB : IsOpen B := isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  let F (x : V n) (z : ℂ) := z⁻¹ ^ j • z⁻¹ • f (z • x)
  have hZ (z : ℂ) (hz : z ∈ sphere (0 : ℂ) r) : z ≠ 0 := by
    intro h
    subst z
    exact hr.ne (by simpa using hz)
  have hMap : MapsTo (fun p : V n × ℂ => p.2 • p.1) (B ×ˢ sphere 0 r) (ball 0 R) := by
    intro p hp
    exact sphereRadius_lt_of_closedBall r p.1 hp.1 (sphere_subset_closedBall hp.2)
  have hSmooth : ContDiffOn ℝ 1 F.uncurry (B ×ˢ sphere 0 r) := by
    have hInv : ContDiffOn ℝ 1 (fun p : V n × ℂ => p.2⁻¹) (B ×ˢ sphere 0 r) := by
      intro p hp
      have ha := (analyticAt_inv (𝕜 := ℂ) (hZ p.2 hp.2)).restrictScalars (𝕜 := ℝ)
      exact ha.contDiffAt.comp_contDiffWithinAt p contDiff_snd.contDiffWithinAt
    have hProd : ContDiff ℝ 1 (fun p : V n × ℂ => p.2 • p.1) :=
      contDiff_snd.smul contDiff_fst
    have hJ := ((contDiffOn_real_of_complexDifferentiableOn isOpen_ball hf).of_le (by simp)).comp
      hProd.contDiffOn hMap
    exact (hInv.pow j).smul (hInv.smul hJ)
  have hD (z : ℂ) (hz : z ∈ sphere 0 r) : DifferentiableOn ℂ (fun x => F x z) B := by
    have hLin : Differentiable ℂ (fun x : V n => z • x) := by fun_prop
    have hMapZ : MapsTo (fun x : V n => z • x) B (ball 0 R) := fun x hx =>
      sphereRadius_lt_of_closedBall r x hx (sphere_subset_closedBall hz)
    have h : DifferentiableOn ℂ (fun x : V n => f (z • x)) B := hf.comp hLin.differentiableOn hMapZ
    change DifferentiableOn ℂ (fun x => z⁻¹ ^ j • z⁻¹ • f (z • x)) B
    exact (h.const_smul z⁻¹).const_smul (z⁻¹ ^ j)
  intro x hx
  have hxB : x ∈ B := hx
  have hh := differentiableAt_complex_parametric_circleIntegral (F := F)
    (V := sphere (0 : ℂ) r) (c := 0) hB hxB hr.le Subset.rfl hSmooth hD
  have he (y : V n) : coefficientAt f r j y =
      (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, r), F y z := by
    simp only [coefficientAt, cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply,
      Fin.prod_const, one_pow, one_smul, sub_zero, F]
  rw [funext he]
  exact (hh.const_smul ((2 * Real.pi * I : ℂ)⁻¹)).differentiableWithinAt

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each radial Taylor term extends to an entire function on the
ambient coordinate space. -/
theorem radialTaylorCoefficient_differentiable (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (j : ℕ) :
    Differentiable ℂ (radialTaylorCoefficient f R j) := by
  intro x
  let r := R / (2 * (‖x‖ + 1))
  have hr : 0 < r := (radialTaylorRadius_conditions hR x).1
  let B : Set (V n) := {y | r * ‖y‖ < R}
  have hB : IsOpen B := isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  have hx : x ∈ B := (radialTaylorRadius_conditions hR x).2
  have hd : DifferentiableOn ℂ (coefficientAt f r j) B :=
    coefficientAt_differentiableOn hf hr j
  refine ((hd x hx).differentiableAt (hB.mem_nhds hx)).congr_of_eventuallyEq ?_
  filter_upwards [hB.mem_nhds hx] with y hy
  exact coefficient_eq_at_radius hR hf hr j y hy

set_option maxHeartbeats 4500000 in
/-- The Taylor terms sum to the function at each point in its ball. -/
theorem radialTaylorCoefficient_hasSum (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) {x : V n} (hx : x ∈ ball 0 R) :
    HasSum (fun j => radialTaylorCoefficient f R j x) (f x) := by
  let r := (1 + R / (max ‖x‖ (R / 2))) / 2
  have hM : 0 < max ‖x‖ (R / 2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hMR : max ‖x‖ (R / 2) < R := max_lt (mem_ball_zero_iff.mp hx) (by linarith)
  have hDiv : 1 < R / max ‖x‖ (R / 2) := (lt_div_iff₀ hM).mpr (by simpa using hMR)
  have hr : 1 < r := by
    dsimp [r]
    linarith
  have hrx : r * ‖x‖ < R := by
    calc
      r * ‖x‖ ≤ r * max ‖x‖ (R / 2) := mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hr.le)
      _ < R := by
        dsimp [r]
        rw [div_mul_eq_mul_div, add_mul, one_mul, div_mul_cancel₀ _ hM.ne']
        linarith
  let r₀ : ℝ≥0 := ⟨r, (zero_lt_one.trans hr).le⟩
  have hp := radialSlice_hasFPowerSeriesOnBall hf (r := r₀) (zero_lt_one.trans hr) x hrx
  have hOne : (1 : ℂ) ∈ eball 0 r₀ := by rw [eball_coe, mem_ball_zero_iff, norm_one]; exact hr
  have hs := hp.hasSum hOne
  simp only [zero_add, one_smul] at hs
  change HasSum (fun j => coefficientAt f r j x) (f x) at hs
  simpa only [← coefficient_eq_at_radius hR hf (zero_lt_one.trans hr) _ x hrx] using hs

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem coefficientAt_norm_le
    (hf : DifferentiableOn ℂ f (ball 0 R)) {t : ℝ} (ht : 0 < t)
    (j : ℕ) (x : V n) (hx : t * ‖x‖ < R)
    {M : ℝ} (hM : ∀ z ∈ sphere (0 : ℂ) t, ‖f (z • x)‖ ≤ M) :
    ‖coefficientAt f t j x‖ ≤ M * t⁻¹ ^ j := by
  let g (z : ℂ) := f (z • x)
  have hC : ContinuousOn (fun θ : ℝ => ‖g (circleMap 0 t θ)‖)
      (uIcc 0 (2 * Real.pi)) := by
    have hMap : MapsTo (fun θ : ℝ => circleMap (0 : ℂ) t θ • x)
        (uIcc 0 (2 * Real.pi)) (ball 0 R) := fun θ _ =>
      sphereRadius_lt_of_closedBall t x hx (sphere_subset_closedBall (circleMap_mem_sphere _ ht.le θ))
    apply ContinuousOn.norm
    have hCont : Continuous (fun θ : ℝ => circleMap (0 : ℂ) t θ • x) :=
      (continuous_circleMap _ _).smul continuous_const
    exact hf.continuousOn.comp hCont.continuousOn hMap
  have hp : 0 < 2 * Real.pi := by positivity
  have hI := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hp.le hC.intervalIntegrable
    (intervalIntegrable_const (c := M)) (fun θ _ => hM _ (circleMap_mem_sphere _ ht.le θ))
  have hA : (2 * Real.pi)⁻¹ * (∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap 0 t θ)‖) ≤ M := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hI
    calc
      _ ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * M) :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hp.le)
      _ = M := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  calc
    ‖coefficientAt f t j x‖ ≤ ‖cauchyPowerSeries g 0 t j‖ := by
      simpa only [coefficientAt, g, norm_one, Finset.prod_const_one, mul_one] using
        (cauchyPowerSeries g 0 t j).le_opNorm (fun _ => 1)
    _ ≤ _ := (norm_cauchyPowerSeries_le g 0 t j).trans (by
      rw [abs_of_pos ht]
      exact mul_le_mul_of_nonneg_right hA (pow_nonneg (inv_nonneg.mpr ht.le) _))

set_option maxHeartbeats 5800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Finite sums of the entire radial Taylor terms approximate a
holomorphic function uniformly on smaller closed concentric balls. -/
theorem exists_entire_approximation_on_closedBall {r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : V n → ℂ, Differentiable ℂ p ∧ ∀ x ∈ closedBall 0 r, ‖f x - p x‖ < ε := by
  let s := (r + R) / 2
  let t := s / r
  have ht : 1 < t := (lt_div_iff₀ hr).mpr (by dsimp [s]; linarith)
  have ht0 := zero_lt_one.trans ht
  have hs : s < R := by dsimp [s]; linarith
  have hSub : closedBall (0 : V n) s ⊆ ball 0 R :=
    closedBall_subset_ball hs
  have hBdd := (isCompact_closedBall (0 : V n) s).bddAbove_image
    (hf.continuousOn.mono hSub).norm
  obtain ⟨M, hM⟩ := hBdd
  let a := radialTaylorCoefficient f R
  have hBound (j : ℕ) (x : V n) (hx : x ∈ closedBall 0 r) : ‖a j x‖ ≤ M * t⁻¹ ^ j := by
    have htr : t * ‖x‖ ≤ s := by
      calc
        t * ‖x‖ ≤ t * r := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) ht0.le
        _ = s := div_mul_cancel₀ _ hr.ne'
    change ‖radialTaylorCoefficient f R j x‖ ≤ _
    rw [coefficient_eq_at_radius (hr.trans hrR) hf ht0 j x (htr.trans_lt hs)]
    apply coefficientAt_norm_le hf ht0 j x (htr.trans_lt hs)
    intro z hz
    apply hM
    refine ⟨z • x, mem_closedBall_zero_iff.mpr ?_, rfl⟩
    rw [norm_smul, show ‖z‖ = t by simpa using hz]
    exact htr
  have hSum := (summable_geometric_of_lt_one (inv_nonneg.mpr ht0.le)
    ((inv_lt_one₀ ht0).mpr ht)).mul_left M
  have hU := tendstoUniformlyOn_tsum_nat hSum hBound
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hU ε hε).exists
  refine ⟨fun x => ∑ j ∈ Finset.range N, a j x, ?_, fun x hx => ?_⟩
  · exact Differentiable.fun_sum (fun j _ => radialTaylorCoefficient_differentiable (hr.trans hrR) hf j)
  · have h := hN x hx
    rw [(radialTaylorCoefficient_hasSum (hr.trans hrR) hf (closedBall_subset_ball hrR hx)).tsum_eq,
      dist_eq_norm] at h
    exact h

end

end Uniruledness.AbelianCover
