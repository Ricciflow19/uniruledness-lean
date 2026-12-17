import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A cutoff supported on the unit interval with a derivative bound
arbitrarily close to the slope of the linear cutoff. -/

namespace Uniruledness.AbelianCover

open MeasureTheory Set
open scoped ContDiff Interval

noncomputable section

/-- The integral of a smooth density with a long unit plateau gives
a cutoff with an arbitrarily small excess over the optimal derivative bound. -/
theorem exists_sharp_morse_transverse_cutoff {C : ℝ} (hC : 1 < C) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ χ 0 = 1 ∧ (∀ s ≥ 1, χ s = 0) ∧
      (∀ s, χ s ∈ Icc (0 : ℝ) 1) ∧ ∀ s, deriv χ s ∈ Icc (-C) 0 := by
  let δ := (1 - C⁻¹) / 4
  have hC₀ : 0 < C := zero_lt_one.trans hC
  have hInv : C⁻¹ < 1 := (inv_lt_one₀ hC₀).mpr hC
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδL : δ ≤ 1 - δ := by dsimp [δ]; linarith [inv_pos.mpr hC₀]
  have hδR : 1 - δ ≤ 1 := sub_le_self _ hδ.le
  let ρ (t : ℝ) := Real.smoothTransition (t / δ) * Real.smoothTransition ((1 - t) / δ)
  have hρ : ContDiff ℝ ∞ ρ :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ))
  have hρRange (t : ℝ) : ρ t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      calc
        ρ t ≤ 1 * Real.smoothTransition ((1 - t) / δ) :=
          mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        _ ≤ 1 := by rw [one_mul]; exact Real.smoothTransition.le_one _⟩
  have hρOne (t : ℝ) (ht : t ∈ Icc δ (1 - δ)) : ρ t = 1 := by
    change Real.smoothTransition (t / δ) * Real.smoothTransition ((1 - t) / δ) = 1
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith [ht.1])),
      Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith [ht.2])), mul_one]
  let F (s : ℝ) := ∫ t in 0..s, ρ t
  let m := F 1
  have hIntegral (a b : ℝ) : IntervalIntegrable ρ volume a b := hρ.continuous.intervalIntegrable a b
  have hJoin : (∫ t in 0..δ, ρ t) + (∫ t in δ..1 - δ, ρ t) + (∫ t in 1 - δ..1, ρ t) = m := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hIntegral _ _) (hIntegral _ _),
      intervalIntegral.integral_add_adjacent_intervals (hIntegral _ _) (hIntegral _ _)]
  have hMiddle : (∫ t in δ..1 - δ, ρ t) = 1 - 2 * δ := by
    rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le hδL] : EqOn ρ (fun _ => (1 : ℝ)) [[δ, 1 - δ]]),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hInvM : C⁻¹ < m := by
    rw [hMiddle] at hJoin
    have hL := intervalIntegral.integral_nonneg_of_forall (μ := volume) hδ.le (fun t => (hρRange t).1)
    have hR := intervalIntegral.integral_nonneg_of_forall (μ := volume) hδR (fun t => (hρRange t).1)
    dsimp [δ] at hJoin
    linarith
  have hm : 0 < m := (inv_pos.mpr hC₀).trans hInvM
  have hFDer (s : ℝ) : HasDerivAt F (ρ s) s := (hρ.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hFSmooth : ContDiff ℝ ∞ F :=
    contDiff_infty_iff_deriv.mpr ⟨fun s => (hFDer s).differentiableAt, by
      convert hρ using 1
      exact funext (fun s => (hFDer s).deriv)⟩
  let χ (s : ℝ) := 1 - F s / m
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub (hFSmooth.div_const m)
  have hχDer (s : ℝ) : deriv χ s = -(ρ s / m) := (((hFDer s).div_const m).const_sub 1).deriv
  have hχ₀ : χ 0 = 1 := by simp [χ, F]
  have hχ₁ (s : ℝ) (hs : 1 ≤ s) : χ s = 0 := by
    have hOff : (∫ t in 1..s, ρ t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) ?_, intervalIntegral.integral_zero]
      intro t ht
      rw [uIcc_of_le hs] at ht
      simp [ρ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.1) hδ.le)]
    have h := intervalIntegral.integral_add_adjacent_intervals (hIntegral 0 1) (hIntegral 1 s)
    change m + (∫ t in 1..s, ρ t) = F s at h
    rw [hOff, add_zero] at h
    simp [χ, ← h, hm.ne']
  have hχLeft (s : ℝ) (hs : s ≤ 0) : χ s = 1 := by
    have hF₀ : F s = 0 := by
      unfold F
      rw [intervalIntegral.integral_congr (g := fun _ => 0) ?_, intervalIntegral.integral_zero]
      intro t ht
      rw [uIcc_of_ge hs] at ht
      simp [ρ, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht.2 hδ.le)]
    simp [χ, hF₀]
  have hNonpos (s : ℝ) : deriv χ s ≤ 0 := by
    rw [hχDer]; exact neg_nonpos.mpr (div_nonneg (hρRange s).1 hm.le)
  have hAnti : Antitone χ := by
    intro s t hst
    have hAdd := intervalIntegral.integral_add_adjacent_intervals (hIntegral 0 s) (hIntegral s t)
    have hMass := intervalIntegral.integral_nonneg_of_forall (μ := volume) hst (fun v => (hρRange v).1)
    change F s + (∫ v in s..t, ρ v) = F t at hAdd
    have hFT : F s ≤ F t := by linarith
    exact sub_le_sub_left (div_le_div_of_nonneg_right hFT hm.le) 1
  refine ⟨χ, hχ, hχ₀, hχ₁, fun s => ?_, fun s => ⟨?_, hNonpos s⟩⟩
  · have hA : χ (max 1 s) = 0 := hχ₁ _ (le_max_left _ _)
    have hB : χ (min 0 s) = 1 := hχLeft _ (min_le_left _ _)
    exact ⟨hA ▸ hAnti (le_max_right _ _), hB ▸ hAnti (min_le_right _ _)⟩
  · rw [hχDer, neg_le_neg_iff, div_le_iff₀ hm]
    have hScale := mul_le_mul_of_nonneg_left hInvM.le hC₀.le
    rw [mul_inv_cancel₀ hC₀.ne'] at hScale
    exact (hρRange s).2.trans hScale

end

end Uniruledness.AbelianCover
