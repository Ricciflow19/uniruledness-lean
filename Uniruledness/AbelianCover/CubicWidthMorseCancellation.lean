import Uniruledness.AbelianCover.CubicMorseConnectingProfile
import Uniruledness.AbelianCover.MorseHeightWidthCore
import Uniruledness.AbelianCover.HeightDependentMorseTubeCancellation

/-! A full width core for the cubic Morse profile allows a supported
cancellation near its common regular crossover height. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ

variable {E V D M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [T2Space M] [ChartedSpace D M] [IsManifold (J D) ∞ M]

/-- On the indicated cubic interval the heights stay between the two
critical values. -/
theorem cubicMorseConnectingProfile_range {a b : ℝ} (hab : a ≤ b) {s : ℝ}
    (hs : s ∈ Icc (-(1 / 2 : ℝ)) (3 / 2)) :
    cubicMorseConnectingProfile a b s ∈ Icc a b := by
  have hL : cubicMorseConnectingProfile a b s = a + (b - a) * (s ^ 2 * (3 - 2 * s)) := by
    unfold cubicMorseConnectingProfile
    ring
  have hU : cubicMorseConnectingProfile a b s = b - (b - a) * ((1 - s) ^ 2 * (1 + 2 * s)) := by
    unfold cubicMorseConnectingProfile
    ring
  exact ⟨by rw [hL]; exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab)
      (mul_nonneg (sq_nonneg _) (by linarith [hs.2]))),
    by rw [hU]; exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hab)
      (mul_nonneg (sq_nonneg _) (by linarith [hs.1])))⟩

set_option maxHeartbeats 9000000 in
/-- The widened core removes the actual two critical points while keeping
both the original and modified support in the prescribed open height band. -/
theorem exists_cancel_morse_pair_of_cubic_width_chart
    (f : M → ℝ) (hf : ContMDiff (J D) R ∞ f) (p q : M)
    {a b m : ℝ} (hap : a < f p) (hpm : f p < m) (hmq : m < f q) (hqb : f q < b)
    (S : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hS : ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ S S.source)
    (hSi : ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ S.symm S.target)
    {l u : ℝ} (hl : l ∈ Ioo (-(1 / 2 : ℝ)) 0) (hu : u ∈ Ioo (1 : ℝ) (3 / 2))
    (hp : S (0, 0) = p) (hq : S (1, 0) = q)
    (hCritBand : ∀ x, f x ∈ Ioo a b → mfderiv (J D) R f x = 0 → x ∈ ({p, q} : Set M)) :
    let H := cubicMorseConnectingProfile (f p) (f q)
    H l = m → H u = m →
    (∀ z ∈ S.source, f (S z) = H z.1 + quadraticMorseFunction z.2) →
    (∃ ε > 0, ∃ δ > 0, morseHeightWidthRegion H m ε (l - δ) (u + δ) ⊆ S.source) →
    ∃ g : M → ℝ, ContMDiff (J D) R ∞ g ∧
      (∃ K ⊆ S.target, IsCompact K ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo a b) ∧ MapsTo g K (Ioo a b)) ∧
      {x | mfderiv (J D) R g x = 0} = {x | mfderiv (J D) R f x = 0} \ {p, q} := by
  dsimp only
  intro hlH huH hProfile hWidths
  let H := cubicMorseConnectingProfile (f p) (f q)
  have hH : ContDiff ℝ ∞ H := contDiff_cubicMorseConnectingProfile _ _
  obtain ⟨η, hη, δ, hδ, hDomain⟩ := hWidths
  let ε := min η (min ((f p - a) / 2) ((b - f q) / 2))
  have hε : 0 < ε := lt_min hη (lt_min (half_pos (sub_pos.mpr hap)) (half_pos (sub_pos.mpr hqb)))
  have hεη : ε ≤ η := min_le_left _ _
  have hεa : ε ≤ (f p - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεb : ε ≤ (b - f q) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  change H l = m at hlH
  change H u = m at huH
  have hNearL : ∀ᶠ t in 𝓝 l, H t < m + ε / 4 :=
    hH.continuous.continuousAt.eventually (Iio_mem_nhds (by rw [hlH]; linarith))
  have hNearU : ∀ᶠ t in 𝓝 u, m - ε / 4 < H t :=
    hH.continuous.continuousAt.eventually (Ioi_mem_nhds (by rw [huH]; linarith))
  obtain ⟨r₀, hr₀, hBallL⟩ := Metric.mem_nhds_iff.mp hNearL
  obtain ⟨r₁, hr₁, hBallU⟩ := Metric.mem_nhds_iff.mp hNearU
  let d₀ := min (δ / 2) (min ((l + 1 / 2) / 2) (r₀ / 2))
  let d₁ := min (δ / 2) (min ((3 / 2 - u) / 2) (r₁ / 2))
  have hd₀ : 0 < d₀ := lt_min (half_pos hδ) (lt_min (half_pos (by linarith [hl.1])) (half_pos hr₀))
  have hd₁ : 0 < d₁ := lt_min (half_pos hδ) (lt_min (half_pos (sub_pos.mpr hu.2)) (half_pos hr₁))
  let l' := l - d₀
  let u' := u + d₁
  have hl' : l' < l := sub_lt_self _ hd₀
  have hu' : u < u' := lt_add_of_pos_right _ hd₁
  have hl'D : l - δ ≤ l' := by dsimp [l']; linarith [min_le_left (δ / 2) (min ((l + 1 / 2) / 2) (r₀ / 2))]
  have hu'D : u' ≤ u + δ := by dsimp [u']; linarith [min_le_left (δ / 2) (min ((3 / 2 - u) / 2) (r₁ / 2))]
  have hl'R : -(1 / 2 : ℝ) ≤ l' := by
    have he : d₀ ≤ (l + 1 / 2) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [l']; linarith [hl.1]
  have hu'R : u' ≤ 3 / 2 := by
    have he : d₁ ≤ (3 / 2 - u) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [u']; linarith [hu.2]
  have hEndL : H l' ≤ m + ε / 4 := by
    have ht : l' ∈ ball l r₀ := by
      have hBound : d₀ ≤ r₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      change dist l' l < r₀
      rw [Real.dist_eq, show l' - l = -d₀ by dsimp [l']; ring, abs_neg, abs_of_pos hd₀]
      linarith
    exact (hBallL ht).le
  have hEndU : m - ε / 4 ≤ H u' := by
    have ht : u' ∈ ball u r₁ := by
      have hBound : d₁ ≤ r₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      change dist u' u < r₁
      rw [Real.dist_eq, show u' - u = d₁ by dsimp [u']; ring, abs_of_pos hd₁]
      linarith
    exact (hBallU ht).le
  have hNegL (t : ℝ) (ht : t < 0) : deriv H t < 0 := by
    rw [show deriv H t = _ from deriv_cubicMorseConnectingProfile _ _ t]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.mpr (hpm.trans hmq))) ht)
      (sub_pos.mpr (ht.trans zero_lt_one))
  have hNegU (t : ℝ) (ht : 1 < t) : deriv H t < 0 := by
    rw [show deriv H t = _ from deriv_cubicMorseConnectingProfile _ _ t]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) (sub_pos.mpr (hpm.trans hmq))) (zero_lt_one.trans ht))
      (sub_neg.mpr ht)
  have hAntiL : StrictAntiOn H (Iio (0 : ℝ)) :=
    strictAntiOn_of_deriv_neg (convex_Iio _) hH.continuous.continuousOn (fun t ht => hNegL t (interior_subset ht))
  have hAntiU : StrictAntiOn H (Ioi (1 : ℝ)) :=
    strictAntiOn_of_deriv_neg (convex_Ioi _) hH.continuous.continuousOn (fun t ht => hNegU t (interior_subset ht))
  have hOrder : H u' < H l' := by
    have hL := hAntiL (hl'.trans hl.2) hl.2 hl'
    have hU := hAntiU hu.1 (hu.1.trans hu') hu'
    rw [hlH] at hL
    rw [huH] at hU
    exact hU.trans hL
  have hSub : ∀ t ∈ Icc l' u', {t} ×ˢ
      (closedBall (0 : E) (Real.sqrt (max (H t - m) 0 + ε)) ×ˢ
        closedBall (0 : V) (Real.sqrt (max (m - H t) 0 + ε))) ⊆ S.source := by
    intro t ht
    rintro ⟨s, x, y⟩ ⟨hs, hx, hy⟩
    change s = t at hs
    subst s
    apply hDomain
    exact ⟨⟨hl'D.trans ht.1, ht.2.trans hu'D⟩,
      closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith [hεη])) hx,
      closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith [hεη])) hy⟩
  have hl'u' : l' < u' := (hl'.trans hl.2).trans (zero_lt_one.trans (hu.1.trans hu'))
  exact exists_cancel_separable_morse_tube_with_height_dependent_widths_in_band
    f hf p q S hS hSi hl'u' hε hpm.le hmq.le (by linarith [hεa]) (by linarith [hεb])
    H hH hOrder (hNegL _ (hl'.trans hl.2)) (hNegU _ (hu.1.trans hu')) hEndL hEndU
    (fun t ht => cubicMorseConnectingProfile_range (hpm.trans hmq).le
      ⟨hl'R.trans ht.1, ht.2.trans hu'R⟩) hProfile hSub 0 1
    ⟨(hl'.trans hl.2).le, zero_le_one.trans (hu.1.trans hu').le⟩
    ⟨(hl'.trans hl.2).le.trans zero_le_one, (hu.1.trans hu').le⟩ hp hq
    (fun x _ hx hd => hCritBand x hx hd)

end

end Uniruledness.AbelianCover
