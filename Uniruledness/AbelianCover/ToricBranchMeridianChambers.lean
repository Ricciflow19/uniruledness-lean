import Uniruledness.AbelianCover.ToricBranchMovingMeridians

/-!
# Joining meridian parameters between successive crossings
-/

namespace Uniruledness.AbelianCover

open unitInterval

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

end

end Uniruledness.AbelianCover
