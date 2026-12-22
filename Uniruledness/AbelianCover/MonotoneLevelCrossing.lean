import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A strictly positive lower bound on the slope in a regular
height interval gives a unique finite crossing of the interval. -/

namespace Uniruledness.AbelianCover

open Function Set Topology

/-- A nondecreasing differentiable curve crosses a higher level
in finite time if the slope has a strictly positive lower bound
at all heights between the initial and target levels. -/
theorem exists_unique_higher_level_of_monotone (g : ℝ → ℝ)
    (hg : Differentiable ℝ g) (hMono : Monotone g) {b δ : ℝ}
    (hb : g 0 < b) (hδ : 0 < δ)
    (hDer : ∀ t, g t ∈ Icc (g 0) b → δ ≤ deriv g t) :
    ∃! t, g t = b := by
  let T := (b - g 0) / δ + 1
  have hT : 0 < T := add_pos (div_pos (sub_pos.mpr hb) hδ) zero_lt_one
  have hHigh : b ≤ g T := by
    by_contra! hLow
    have hInside (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : g t ∈ Icc (g 0) b :=
      ⟨hMono ht.1, (hMono ht.2).trans hLow.le⟩
    have hLower := (convex_Icc (0 : ℝ) T).mul_sub_le_image_sub_of_le_deriv
      hg.continuous.continuousOn hg.differentiableOn
      (fun t ht => hDer t (hInside t (interior_subset ht)))
      0 (left_mem_Icc.mpr hT.le) T (right_mem_Icc.mpr hT.le) hT.le
    have hTime : δ * (T - 0) = b - g 0 + δ := by
      simp only [T, sub_zero, mul_add, mul_one]
      rw [mul_div_cancel₀ _ hδ.ne']
    rw [hTime] at hLower
    linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hT.le hg.continuous.continuousOn
    (show b ∈ Icc (g 0) (g T) from ⟨hb.le, hHigh⟩)
  refine ⟨t, ht, ?_⟩
  intro s hs
  by_contra hne
  have hDistinct : min s t < max s t := min_lt_max.mpr hne
  have hMin : g (min s t) = b := by rw [Monotone.map_min hMono, hs, ht, min_self]
  have hMax : g (max s t) = b := by rw [Monotone.map_max hMono, hs, ht, max_self]
  have hInside (w : ℝ) (hw : w ∈ Icc (min s t) (max s t)) : g w ∈ Icc (g 0) b := by
    have hl := hMono hw.1
    have hu := hMono hw.2
    rw [hMin] at hl
    rw [hMax] at hu
    exact ⟨hb.le.trans hl, hu⟩
  have hLower := (convex_Icc (min s t) (max s t)).mul_sub_le_image_sub_of_le_deriv
    hg.continuous.continuousOn hg.differentiableOn
    (fun w hw => hDer w (hInside w (interior_subset hw)))
    (min s t) (left_mem_Icc.mpr hDistinct.le) (max s t) (right_mem_Icc.mpr hDistinct.le) hDistinct.le
  rw [hMin, hMax, sub_self] at hLower
  exact (not_le_of_gt (mul_pos hδ (sub_pos.mpr hDistinct))) hLower

/-- The corresponding backward crossing of a lower level is
obtained by reversing time and negating the height. -/
theorem exists_unique_lower_level_of_monotone (g : ℝ → ℝ)
    (hg : Differentiable ℝ g) (hMono : Monotone g) {b δ : ℝ}
    (hb : b < g 0) (hδ : 0 < δ)
    (hDer : ∀ t, g t ∈ Icc b (g 0) → δ ≤ deriv g t) :
    ∃! t, g t = b := by
  let k (t : ℝ) := -g (-t)
  have hk : Differentiable ℝ k := (hg.comp differentiable_neg).neg
  have hKMono : Monotone k := fun s t h => neg_le_neg (hMono (neg_le_neg h))
  have hKZero : k 0 = -g 0 := by simp [k]
  have hSlope (t : ℝ) : deriv k t = deriv g (-t) := by
    have hd : HasDerivAt g (deriv g (-t)) (-t) := (hg (-t)).hasDerivAt
    have hc := (hd.comp t ((hasDerivAt_id t).neg)).neg
    have hc' : HasDerivAt k (deriv g (-t)) t := by
      rw [mul_neg_one, neg_neg] at hc
      exact hc
    exact hc'.deriv
  have hKDer (t : ℝ) (ht : k t ∈ Icc (k 0) (-b)) : δ ≤ deriv k t := by
    rw [hSlope]
    rw [hKZero] at ht
    exact hDer (-t) ⟨neg_le_neg_iff.mp ht.2, neg_le_neg_iff.mp ht.1⟩
  obtain ⟨t, ht, hUniq⟩ := exists_unique_higher_level_of_monotone k hk hKMono
    (show k 0 < -b from hKZero.symm ▸ neg_lt_neg hb) hδ hKDer
  refine ⟨-t, neg_injective ht, ?_⟩
  intro s hs
  have h := hUniq (-s) (by simp [k, hs])
  exact (neg_neg s).symm.trans (congrArg Neg.neg h)

end Uniruledness.AbelianCover
