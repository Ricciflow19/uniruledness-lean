import Uniruledness.AbelianCover.CompactNormalTube
import Uniruledness.AbelianCover.ManifoldLocalInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Uniruledness.AbelianCover.ExtendedConnectingOrbitHeight

/-! A cubic profile has two monotone quadratic radial
coordinates up to one common regular crossover height. -/

namespace Uniruledness.AbelianCover

open Set Function
open scoped ContDiff Manifold

noncomputable section

/-- The cubic Morse profile with a minimum at zero and a maximum at one. -/
def cubicMorseConnectingProfile (a b t : ℝ) : ℝ :=
  a + (b - a) * (3 * t ^ 2 - 2 * t ^ 3)

theorem contDiff_cubicMorseConnectingProfile (a b : ℝ) :
    ContDiff ℝ ∞ (cubicMorseConnectingProfile a b) := by
  unfold cubicMorseConnectingProfile
  fun_prop

@[simp] theorem cubicMorseConnectingProfile_zero (a b : ℝ) : cubicMorseConnectingProfile a b 0 = a := by
  simp [cubicMorseConnectingProfile]

@[simp] theorem cubicMorseConnectingProfile_one (a b : ℝ) : cubicMorseConnectingProfile a b 1 = b := by
  norm_num [cubicMorseConnectingProfile]

theorem cubicMorseConnectingProfile_reflect (a b t : ℝ) :
    cubicMorseConnectingProfile a b (1 - t) = a + b - cubicMorseConnectingProfile a b t := by
  unfold cubicMorseConnectingProfile
  ring

theorem deriv_cubicMorseConnectingProfile (a b t : ℝ) :
    deriv (cubicMorseConnectingProfile a b) t = 6 * (b - a) * t * (1 - t) := by
  have h := (((((hasDerivAt_id t).pow 2).const_mul (3 : ℝ)).sub
    (((hasDerivAt_id t).pow 3).const_mul (2 : ℝ))).const_mul (b - a)).const_add a
  have hd : HasDerivAt (cubicMorseConnectingProfile a b)
      ((b-a) * (3 * (2 * t) - 2 * (3 * t^2))) t := by
    convert h using 1
    · funext x
      rfl
    · simp only [id_eq]
      ring
  rw [hd.deriv]
  ring

/-- Choose the outer and inner preimages of the crossover height. -/
theorem exists_cubic_morse_crossover_parameters {a b m : ℝ} (hm : m ∈ Ioo a b) :
    let H := cubicMorseConnectingProfile a b
    ∃ l ∈ Ioo (-(1 / 2 : ℝ)) 0, ∃ c ∈ Ioo (0 : ℝ) 1, ∃ u ∈ Ioo (1 : ℝ) (3 / 2),
      H l = m ∧ H c = m ∧ H u = m ∧
      (∀ t ∈ Icc l c, H t ∈ Icc a m) ∧ (∀ t ∈ Icc c u, H t ∈ Icc m b) := by
  dsimp only
  let H := cubicMorseConnectingProfile a b
  have hab := hm.1.trans hm.2
  have hH := contDiff_cubicMorseConnectingProfile a b
  have h₀ : H 0 = a := cubicMorseConnectingProfile_zero a b
  have h₁ : H 1 = b := cubicMorseConnectingProfile_one a b
  have hL : H (-(1 / 2 : ℝ)) = b := by norm_num [H, cubicMorseConnectingProfile]
  have hU : H (3 / 2 : ℝ) = a := by norm_num [H, cubicMorseConnectingProfile]
  obtain ⟨l, hl, hLm⟩ := intermediate_value_Icc'
    (by norm_num : -(1 / 2 : ℝ) ≤ 0) hH.continuous.continuousOn (show m ∈ Icc (H 0) (H (-(1 / 2 : ℝ))) by
      rw [h₀, hL]; exact Ioo_subset_Icc_self hm)
  obtain ⟨c, hc, hCm⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hH.continuous.continuousOn (show m ∈ Icc (H 0) (H 1) by rw [h₀, h₁]; exact Ioo_subset_Icc_self hm)
  obtain ⟨u, hu, hUm⟩ := intermediate_value_Icc'
    (by norm_num : (1 : ℝ) ≤ 3 / 2) hH.continuous.continuousOn (show m ∈ Icc (H (3 / 2 : ℝ)) (H 1) by
      rw [hU, h₁]; exact Ioo_subset_Icc_self hm)
  change H l = m at hLm
  change H c = m at hCm
  change H u = m at hUm
  have hl' : l ∈ Ioo (-(1 / 2 : ℝ)) 0 :=
    ⟨lt_of_le_of_ne hl.1 (fun e => hm.2.ne (hLm.symm.trans (e.symm ▸ hL))),
      lt_of_le_of_ne hl.2 (fun e => hm.1.ne (h₀.symm.trans (e ▸ hLm)))⟩
  have hc' : c ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hc.1 (fun e => hm.1.ne (h₀.symm.trans (e.symm ▸ hCm))),
      lt_of_le_of_ne hc.2 (fun e => hm.2.ne (hCm.symm.trans (e ▸ h₁)))⟩
  have hu' : u ∈ Ioo (1 : ℝ) (3 / 2) :=
    ⟨lt_of_le_of_ne hu.1 (fun e => hm.2.ne (hUm.symm.trans (e.symm ▸ h₁))),
      lt_of_le_of_ne hu.2 (fun e => hm.1.ne (hU.symm.trans (e ▸ hUm)))⟩
  have hMid : MonotoneOn H (Icc (0 : ℝ) 1) :=
    (strictMonoOn_of_deriv_pos (convex_Icc _ _) hH.continuous.continuousOn (by
      intro t ht
      rw [interior_Icc] at ht
      rw [show deriv H t = _ from deriv_cubicMorseConnectingProfile a b t]
      exact mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) ht.1) (sub_pos.mpr ht.2))).monotoneOn
  have hLeft : AntitoneOn H (Iic (0 : ℝ)) :=
    (strictAntiOn_of_deriv_neg (convex_Iic _) hH.continuous.continuousOn (by
      intro t ht
      rw [interior_Iic] at ht
      rw [show deriv H t = _ from deriv_cubicMorseConnectingProfile a b t]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.mpr hab)) ht)
        (sub_pos.mpr (ht.trans zero_lt_one)))).antitoneOn
  have hRight : AntitoneOn H (Ici (1 : ℝ)) :=
    (strictAntiOn_of_deriv_neg (convex_Ici _) hH.continuous.continuousOn (by
      intro t ht
      rw [interior_Ici] at ht
      rw [show deriv H t = _ from deriv_cubicMorseConnectingProfile a b t]
      exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) (zero_lt_one.trans ht))
        (sub_neg.mpr ht))).antitoneOn
  refine ⟨l, hl', c, hc', u, hu', hLm, hCm, hUm, ?_, ?_⟩
  · intro t ht
    rcases le_total t 0 with ht₀ | ht₀
    · change a ≤ H t ∧ H t ≤ m
      exact ⟨by simpa only [h₀] using hLeft ht₀ (mem_Iic.mpr le_rfl) ht₀,
        by simpa only [hLm] using hLeft hl'.2.le ht₀ ht.1⟩
    · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀, ht.2.trans hc'.2.le⟩
      change a ≤ H t ∧ H t ≤ m
      exact ⟨by simpa only [h₀] using hMid ⟨le_rfl, zero_le_one⟩ htI ht₀,
        by simpa only [hCm] using hMid htI ⟨hc'.1.le, hc'.2.le⟩ ht.2⟩
  · intro t ht
    rcases le_total t 1 with ht₁ | ht₁
    · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hc'.1.le.trans ht.1, ht₁⟩
      change m ≤ H t ∧ H t ≤ b
      exact ⟨by simpa only [hCm] using hMid ⟨hc'.1.le, hc'.2.le⟩ htI ht.1,
        by simpa only [h₁] using hMid htI ⟨zero_le_one, le_rfl⟩ ht₁⟩
    · change m ≤ H t ∧ H t ≤ b
      exact ⟨by simpa only [hUm] using hRight ht₁ hu'.1.le ht.2,
        by simpa only [h₁] using hRight (mem_Ici.mpr le_rfl) ht₁ ht₁⟩

private def cubicMorseInitialRadius (d t : ℝ) := t * Real.sqrt (d * (3 - 2 * t))

private theorem cubicMorseInitialRadius_sq (a b : ℝ) {t : ℝ} (hab : a ≤ b) (ht : t < 1) :
    cubicMorseConnectingProfile a b t = a + cubicMorseInitialRadius (b - a) t ^ 2 := by
  have h : 0 ≤ (b - a) * (3 - 2 * t) := mul_nonneg (sub_nonneg.mpr hab) (by linarith)
  rw [cubicMorseConnectingProfile, cubicMorseInitialRadius, mul_pow, Real.sq_sqrt h]
  ring

set_option maxHeartbeats 6200000 in
/-- The cubic admits signed smooth radial coordinates on both
entire endpoint intervals, including the opposite branches. -/
theorem exists_cubic_morse_radial_parameter_charts {a b : ℝ} (hab : a < b) :
    let H := cubicMorseConnectingProfile a b
    ∃ P Q : OpenPartialHomeomorph ℝ ℝ,
      P.source = Iio 1 ∧ Q.source = Ioi 0 ∧
      ContDiffOn ℝ ∞ P P.source ∧ ContDiffOn ℝ ∞ P.symm P.target ∧
      ContDiffOn ℝ ∞ Q Q.source ∧ ContDiffOn ℝ ∞ Q.symm Q.target ∧
      P 0 = 0 ∧ Q 1 = 0 ∧
      (∀ t ∈ P.source, H t = a + (P t) ^ 2) ∧ (∀ t ∈ Q.source, H t = b - (Q t) ^ 2) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < P t ∧ 0 < Q t) := by
  dsimp only
  let H := cubicMorseConnectingProfile a b
  let R := cubicMorseInitialRadius (b - a)
  have hD₀ : 0 < b - a := sub_pos.mpr hab
  have hRoot (t : ℝ) (ht : t ∈ Iio (1 : ℝ)) : 0 < (b - a) * (3 - 2 * t) :=
    mul_pos hD₀ (by linarith [show t < 1 from ht])
  have hSmooth : ContDiffOn ℝ ∞ R (Iio 1) := by
    have hs : ContDiff ℝ ∞ (fun t : ℝ => (b - a) * (3 - 2 * t)) := by fun_prop
    exact contDiff_id.contDiffOn.mul (hs.contDiffOn.sqrt fun t ht => (hRoot t ht).ne')
  have hDer (t : ℝ) (ht : t ∈ Iio (1 : ℝ)) : 0 < deriv R t := by
    have hS := hRoot t ht
    have hs₀ := Real.sqrt_pos.mpr hS
    have hh := (((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub 3).const_mul (b - a)
    have he := (hasDerivAt_id t).mul (hh.sqrt hS.ne')
    have hr : deriv R t = 3 * (b - a) * (1 - t) / Real.sqrt ((b - a) * (3 - 2 * t)) := by
      have hd : deriv R t = Real.sqrt ((b-a)*(3-2*t)) - t * (b-a) / Real.sqrt ((b-a)*(3-2*t)) := by
        convert he.deriv using 1
        · rfl
        · simp only [id_eq]
          ring
      rw [hd]
      field_simp [hs₀.ne']
      nlinarith [Real.sq_sqrt hS.le]
    rw [hr]
    exact div_pos (mul_pos (mul_pos (by norm_num) hD₀) (sub_pos.mpr ht)) hs₀
  have hMono : StrictMonoOn R (Iio (1 : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Iio _) hSmooth.continuousOn (fun t ht => hDer t (interior_subset ht))
  have hLocal : IsLocalDiffeomorphOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ R (Iio 1) := by
    rintro ⟨t, ht⟩
    apply isLocalDiffeomorphAt_of_smooth_invertible R t isOpen_Iio ht hSmooth.contMDiffOn
    let D := fderiv ℝ R t
    have hI : Injective D := by
      apply (injective_iff_map_eq_zero D).mpr
      intro x hx
      have he : x • D 1 = 0 := by
        rw [← D.map_smul, smul_eq_mul, mul_one, hx]
      change x * deriv R t = 0 at he
      exact (mul_eq_zero.mp he).resolve_right (hDer t ht).ne'
    let L := (LinearEquiv.ofBijective D.toLinearMap ⟨hI, LinearMap.injective_iff_surjective.mp hI⟩).toContinuousLinearEquiv
    exact ⟨L, by rw [mfderiv_eq_fderiv]; rfl⟩
  obtain ⟨P, hPS, _, hPE, hP, hPi⟩ :=
    exists_openPartialHomeomorph_of_injOn_isLocalDiffeomorphOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      isOpen_Iio hMono.injOn hLocal
  let S : Homeomorph ℝ ℝ :=
    { toFun := fun t => 1 - t, invFun := fun t => 1 - t,
      left_inv := fun t => by ring, right_inv := fun t => by ring,
      continuous_toFun := continuous_const.sub continuous_id, continuous_invFun := continuous_const.sub continuous_id }
  let Q := S.toOpenPartialHomeomorph.trans P
  have hS : ContDiff ℝ ∞ S := contDiff_const.sub contDiff_id
  have hQ : ContDiffOn ℝ ∞ Q Q.source := hP.contDiffOn.comp hS.contDiffOn inter_subset_right
  have hQi : ContDiffOn ℝ ∞ Q.symm Q.target :=
    hS.contDiffOn.comp (hPi.contDiffOn.mono inter_subset_left) (mapsTo_univ _ _)
  have hQS : Q.source = Ioi 0 := by
    ext t
    rw [OpenPartialHomeomorph.trans_source, hPS]
    change (t ∈ univ ∧ 1 - t < 1) ↔ 0 < t
    simp
  refine ⟨P, Q, hPS, hQS, hP.contDiffOn, hPi.contDiffOn, hQ, hQi, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPE]; simp [R, cubicMorseInitialRadius]
  · change P (1 - 1) = 0
    rw [hPE]; simp [R, cubicMorseInitialRadius]
  · intro t ht
    have ht' : t < 1 := mem_Iio.mp (hPS ▸ ht)
    rw [hPE]
    exact cubicMorseInitialRadius_sq a b hab.le ht'
  · intro t ht
    change H t = b - (P (1 - t)) ^ 2
    have ht₀ : 0 < t := mem_Ioi.mp (hQS ▸ ht)
    have he := cubicMorseInitialRadius_sq a b hab.le (show 1 - t < 1 by linarith)
    rw [cubicMorseConnectingProfile_reflect] at he
    rw [hPE]
    dsimp only [R, H]
    linarith
  · intro t ht
    change 0 < P t ∧ 0 < P (1 - t)
    rw [hPE]
    exact ⟨mul_pos ht.1 (Real.sqrt_pos.mpr (hRoot _ ht.2)),
      mul_pos (sub_pos.mpr ht.2) (Real.sqrt_pos.mpr (hRoot _ (show 1 - t < 1 by linarith [ht.1])))⟩

end

end Uniruledness.AbelianCover
