import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Radial volume integral for the projective curvature density
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory MeasureTheory.Measure Real Set

noncomputable section

set_option maxHeartbeats 900000 in
private theorem integral_shifted_rpow_Ioi (c p : ℝ) (hc : 0 < c) (hp : 1 < p) :
    (∫ r : ℝ in Ioi 0, (c + r) ^ (-p)) = c ^ (1 - p) / (p - 1) := by
  have himage : (fun r : ℝ => r + c) '' Ioi 0 = Ioi c := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact lt_add_of_pos_left c hr
    · intro h
      exact ⟨y - c, mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp h)), sub_add_cancel y c⟩
  have hinj : InjOn (fun r : ℝ => r + c) (Ioi 0) := fun _ _ _ _ h => add_right_cancel h
  have hDeriv (r : ℝ) : HasDerivAt (fun r : ℝ => r + c) 1 r := (hasDerivAt_id r).add_const c
  have hSub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r _ => (hDeriv r).hasDerivWithinAt) hinj (fun s : ℝ => s ^ (-p))
  rw [himage, integral_Ioi_rpow_of_lt (show -p < -1 by linarith) hc] at hSub
  have hEq : (∫ r : ℝ in Ioi 0, (c + r) ^ (-p)) =
      (∫ r : ℝ in Ioi 0, |(1 : ℝ)| • (r + c) ^ (-p)) := by
    simp only [abs_one, one_smul, add_comm c]
  rw [hEq, ← hSub, show -p + 1 = 1 - p by ring]
  rw [show 1 - p = -(p - 1) by ring, div_neg, neg_div, neg_neg]

private theorem radial_integral_Ioi (c p : ℝ) (hc : 0 < c) (hp : 1 < p) :
    (∫ r : ℝ in Ioi 0, r * (c + r ^ 2) ^ (-p)) = c ^ (1 - p) / (2 * (p - 1)) := by
  have h := integral_comp_rpow_Ioi_of_pos (g := fun s : ℝ => (c + s) ^ (-p)) (p := (2 : ℝ)) (by norm_num)
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, smul_eq_mul, mul_assoc] at h
  rw [integral_const_mul, integral_shifted_rpow_Ioi c p hc hp] at h
  calc
    _ = (c ^ (1 - p) / (p - 1)) / 2 := by linarith only [h]
    _ = _ := by rw [div_div, mul_comm (p - 1)]

set_option maxHeartbeats 900000 in
/-- The radial reciprocal-power integral in one complex coordinate. -/
theorem complex_integral_add_normSq_rpow (c p : ℝ) (hc : 0 < c) (hp : 1 < p) :
    (∫ z : ℂ, (c + Complex.normSq z) ^ (-p)) = Real.pi * c ^ (1 - p) / (p - 1) := by
  rw [← Complex.integral_comp_polarCoord_symm]
  change (∫ x in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    x.1 • (c + Complex.normSq (Complex.polarCoord.symm x)) ^ (-p)) = _
  have hEq : (∫ x in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      x.1 • (c + Complex.normSq (Complex.polarCoord.symm x)) ^ (-p)) =
      (∫ x in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, (x.1 * (c + x.1 ^ 2) ^ (-p)) * (1 : ℝ)) := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro x _
    change x.1 • (c + Complex.normSq (Complex.polarCoord.symm x)) ^ (-p) =
      x.1 * (c + x.1 ^ 2) ^ (-p) * 1
    rw [Complex.normSq_eq_norm_sq, Complex.norm_polarCoord_symm, sq_abs, smul_eq_mul, mul_one]
  rw [hEq, show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    setIntegral_prod_mul (fun r : ℝ => r * (c + r ^ 2) ^ (-p)) (fun _ : ℝ => (1 : ℝ)),
    radial_integral_Ioi c p hc hp, setIntegral_const, measureReal_def,
    Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith only [Real.pi_pos]), smul_eq_mul, mul_one]
  have hp₀ : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  field_simp [hp₀]
  ring

theorem complex_integrable_add_normSq_rpow (c p : ℝ) (hc : 0 < c) (hp : 1 < p) :
    Integrable (fun z : ℂ => (c + Complex.normSq z) ^ (-p)) := by
  by_contra h
  have hInt := complex_integral_add_normSq_rpow c p hc hp
  rw [integral_undef h] at hInt
  exact (div_pos (mul_pos Real.pi_pos (Real.rpow_pos_of_pos hc _)) (sub_pos.mpr hp)).ne' hInt.symm

set_option maxHeartbeats 1300000 in
/-- The integral of the normalized projective volume density in two affine coordinates. -/
theorem complex_two_integral_projective_density :
    (∫ z : Fin 2 → ℂ, (1 + Complex.normSq (z 0) + Complex.normSq (z 1)) ^ (-(3 : ℝ))) =
      Real.pi ^ 2 / 2 := by
  let F (z : ℂ × ℂ) := (1 + Complex.normSq z.1 + Complex.normSq z.2) ^ (-(3 : ℝ))
  have hPos (z : ℂ) : 0 < 1 + Complex.normSq z :=
    add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg z)
  have hInner (z : ℂ) : (∫ w : ℂ, F (z, w)) =
      Real.pi * (1 + Complex.normSq z) ^ (-(2 : ℝ)) / 2 := by
    simpa only [show (1 : ℝ) - 3 = -2 by norm_num, show (3 : ℝ) - 1 = 2 by norm_num] using
      complex_integral_add_normSq_rpow (1 + Complex.normSq z) 3 (hPos z) (by norm_num)
  have hCont : Continuous F :=
    ((continuous_const.add (Complex.continuous_normSq.comp continuous_fst)).add
      (Complex.continuous_normSq.comp continuous_snd)).rpow_const (fun z => Or.inl (by
        change 1 + Complex.normSq z.1 + Complex.normSq z.2 ≠ 0
        exact (add_pos_of_pos_of_nonneg (hPos z.1) (Complex.normSq_nonneg z.2)).ne'))
  have hNonneg (z : ℂ × ℂ) : 0 ≤ F z := by
    unfold F
    exact Real.rpow_nonneg (by linarith only [Complex.normSq_nonneg z.1, Complex.normSq_nonneg z.2]) _
  have hNormInner (z : ℂ) : (∫ w : ℂ, ‖F (z, w)‖) =
      Real.pi * (1 + Complex.normSq z) ^ (-(2 : ℝ)) / 2 := by
    have hEq (w : ℂ) : ‖F (z, w)‖ = F (z, w) := Real.norm_of_nonneg (hNonneg (z, w))
    simp_rw [hEq, hInner]
  have hIntegrable : Integrable F ((volume : Measure ℂ).prod (volume : Measure ℂ)) := by
    apply (integrable_prod_iff (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ))
      (f := F) hCont.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [] with z
      change Integrable (fun w : ℂ => ((1 + Complex.normSq z) + Complex.normSq w) ^ (-(3 : ℝ))) volume
      exact complex_integrable_add_normSq_rpow (1 + Complex.normSq z) 3 (hPos z) (by norm_num)
    · simp_rw [hNormInner]
      exact ((complex_integrable_add_normSq_rpow 1 2 zero_lt_one (by norm_num)).const_mul Real.pi).div_const 2
  have hProd : (∫ z : ℂ × ℂ, F z) = Real.pi ^ 2 / 2 := by
    rw [show (volume : Measure (ℂ × ℂ)) = (volume : Measure ℂ).prod volume from rfl, integral_prod F hIntegrable]
    simp_rw [hInner, div_eq_mul_inv]
    rw [integral_mul_const, integral_const_mul, complex_integral_add_normSq_rpow 1 2 zero_lt_one (by norm_num)]
    norm_num [Real.one_rpow]
    ring
  exact ((volume_preserving_piFinTwo (fun _ => ℂ)).integral_comp
    (MeasurableEquiv.piFinTwo (fun _ => ℂ)).measurableEmbedding F).trans hProd

end

end Uniruledness.AbelianCover
