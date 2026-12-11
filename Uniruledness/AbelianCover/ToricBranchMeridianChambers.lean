import Uniruledness.AbelianCover.ToricBranchMovingMeridians

/-!
# Joining meridian parameters between successive crossings
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology unitInterval
open scoped Topology

noncomputable section

private def realPunctureDifference (i k : Fin 4) (x : ℝ) : ℝ :=
  toricBranchArrangementRealPuncture i x - toricBranchArrangementRealPuncture k x

private def mixReal (t : I) (x y : ℝ) : ℝ :=
  (1 - (t : ℝ)) * x + (t : ℝ) * y

private theorem mixReal_strictMono (t : I) {x₀ x₁ y₀ y₁ : ℝ} (h₀ : x₀ < y₀) (h₁ : x₁ < y₁) :
    mixReal t x₀ x₁ < mixReal t y₀ y₁ := by
  rcases eq_or_lt_of_le t.property.1 with ht | ht
  · simpa [mixReal, ← ht] using h₀
  · unfold mixReal
    nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr h₀.le),
      mul_pos ht (sub_pos.mpr h₁)]

private theorem realPunctureDifference_mixReal (i k : Fin 4) (t : I) (x y : ℝ) :
    realPunctureDifference i k (mixReal t x y) =
      mixReal t (realPunctureDifference i k x) (realPunctureDifference i k y) := by
  unfold realPunctureDifference toricBranchArrangementRealPuncture mixReal
  ring

private theorem mixReal_neg (t : I) (x y : ℝ) : mixReal t (-x) (-y) = -mixReal t x y := by
  unfold mixReal
  ring

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
/-- If no other puncture changes side relative to a fixed branch,
the straight interpolation of admissible parameters remains admissible. -/
def toricBranchMeridianParameterChamberPath (i : Fin 4)
    (p q : ToricBranchMeridianParameters i)
    (hOrder : ∀ k, k ≠ i → (0 < realPunctureDifference i k p.val.1 ↔
      0 < realPunctureDifference i k q.val.1)) : Path p q where
  toFun t := ⟨(mixReal t p.val.1 q.val.1, mixReal t p.val.2 q.val.2), by
    constructor
    · have h := mixReal_strictMono t p.property.1 q.property.1
      simpa [mixReal] using h
    · intro k hk
      let a := realPunctureDifference i k p.val.1
      let b := realPunctureDifference i k q.val.1
      have ha : p.val.2 < |a| := p.property.2 k hk
      have hb : q.val.2 < |b| := q.property.2 k hk
      change mixReal t p.val.2 q.val.2 < |realPunctureDifference i k (mixReal t p.val.1 q.val.1)|
      rw [realPunctureDifference_mixReal]
      change mixReal t p.val.2 q.val.2 < |mixReal t a b|
      by_cases hA : 0 < a
      · have hB : 0 < b := (hOrder k hk).mp hA
        rw [abs_of_pos hA] at ha
        rw [abs_of_pos hB] at hb
        exact (mixReal_strictMono t ha hb).trans_le (le_abs_self _)
      · have hB : ¬ 0 < b := fun h => hA ((hOrder k hk).mpr h)
        rw [abs_of_nonpos (le_of_not_gt hA)] at ha
        rw [abs_of_nonpos (le_of_not_gt hB)] at hb
        exact ((mixReal_strictMono t ha hb).trans_eq (mixReal_neg t a b)).trans_le (neg_le_abs _)
    ⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk <;> unfold mixReal <;> fun_prop
  source' := by
    apply Subtype.ext
    apply Prod.ext <;> simp [mixReal]
  target' := by
    apply Subtype.ext
    apply Prod.ext <;> simp [mixReal]

/-- At a parameter where the labeled puncture is distinct from all
other punctures, there are admissible circles of arbitrarily small radius. -/
theorem toricBranchMeridianParameters_exists_radius_lt (i : Fin 4) (x : ℝ)
    (hDistinct : ∀ k, k ≠ i →
      toricBranchArrangementRealPuncture i x ≠ toricBranchArrangementRealPuncture k x)
    {R : ℝ} (hR : 0 < R) :
    ∃ p : ToricBranchMeridianParameters i, p.val.1 = x ∧ p.val.2 < R := by
  have hSep : ∀ᶠ r : ℝ in 𝓝 0, ∀ k, k ≠ i → r < |realPunctureDifference i k x| := by
    rw [Filter.eventually_all]
    intro k
    by_cases hk : k = i
    · exact Filter.Eventually.of_forall (fun _ h => (h hk).elim)
    · have hPos : 0 < |realPunctureDifference i k x| := abs_pos.mpr (sub_ne_zero.mpr (hDistinct k hk))
      exact (isOpen_Iio.eventually_mem hPos).mono fun _ h _ => h
  have hSmall : ∀ᶠ r : ℝ in 𝓝 0, r < R := isOpen_Iio.eventually_mem hR
  obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hSep.and hSmall)
  have hr : 0 < ε / 2 := by positivity
  have hrBall : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr]
    linarith
  exact ⟨⟨(x, ε / 2), hr, (hBall _ hrBall).1⟩, rfl, (hBall _ hrBall).2⟩

private theorem crossingSlope_ne_zero {i k : Fin 4} (hik : i ≠ k) :
    (toricBranchArrangementSlope i : ℝ) - (toricBranchArrangementSlope k : ℝ) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  exact hik (toricBranchArrangementSlope_injective (by exact_mod_cast h))

private theorem realPunctureDifference_factor {i k : Fin 4} (hik : i ≠ k) (x : ℝ) :
    realPunctureDifference i k x =
      ((toricBranchArrangementSlope k : ℝ) - (toricBranchArrangementSlope i : ℝ)) *
        (x - (toricBranchArrangementCollision i k : ℝ)) := by
  have hRat : (toricBranchArrangementCollision i k : ℝ) =
      ((toricBranchArrangementOffset k : ℝ) - (toricBranchArrangementOffset i : ℝ)) /
        ((toricBranchArrangementSlope i : ℝ) - (toricBranchArrangementSlope k : ℝ)) := by
    simp [toricBranchArrangementCollision]
  have h := (div_eq_iff (crossingSlope_ne_zero hik)).mp hRat.symm
  unfold realPunctureDifference toricBranchArrangementRealPuncture
  linear_combination h

theorem toricBranchArrangementRealPuncture_eq_iff_collision {i k : Fin 4} (hik : i ≠ k) (x : ℝ) :
    toricBranchArrangementRealPuncture i x = toricBranchArrangementRealPuncture k x ↔
      x = (toricBranchArrangementCollision i k : ℝ) := by
  rw [← sub_eq_zero]
  change realPunctureDifference i k x = 0 ↔ x = _
  rw [realPunctureDifference_factor hik]
  have hk : (toricBranchArrangementSlope k : ℝ) - (toricBranchArrangementSlope i : ℝ) ≠ 0 :=
    crossingSlope_ne_zero hik.symm
  rw [mul_eq_zero, or_iff_right hk, sub_eq_zero]

/-- If the real interval misses every collision involving a fixed label,
its meridian can be transported between any two admissible endpoint
parameters by a path of isolated meridian circles. -/
def toricBranchMeridianParameterPath_of_no_collision (i : Fin 4) (p q : ToricBranchMeridianParameters i)
    (hOrder : p.val.1 ≤ q.val.1)
    (hNo : ∀ k, k ≠ i →
      (toricBranchArrangementCollision i k : ℝ) ∉ Icc p.val.1 q.val.1) : Path p q :=
  toricBranchMeridianParameterChamberPath i p q fun k hk => by
    let c := (toricBranchArrangementCollision i k : ℝ)
    have hSide : c < p.val.1 ∨ q.val.1 < c := by
      by_cases hc : c < p.val.1
      · exact Or.inl hc
      · exact Or.inr (lt_of_not_ge (fun hc' => hNo k hk ⟨le_of_not_gt hc, hc'⟩))
    have hScale : 0 < (q.val.1 - c) / (p.val.1 - c) := by
      rcases hSide with h | h
      · exact div_pos (sub_pos.mpr (h.trans_le hOrder)) (sub_pos.mpr h)
      · exact div_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (hOrder.trans_lt h))
    have hNe : p.val.1 - c ≠ 0 := fun hz => (ne_of_gt hScale) (by rw [hz, div_zero])
    have hFactor : realPunctureDifference i k q.val.1 =
        realPunctureDifference i k p.val.1 * ((q.val.1 - c) / (p.val.1 - c)) := by
      rw [realPunctureDifference_factor hk.symm, realPunctureDifference_factor hk.symm]
      field_simp [c, hNe] <;> ring
    rw [hFactor, mul_pos_iff_of_pos_right hScale]

end

end Uniruledness.AbelianCover
