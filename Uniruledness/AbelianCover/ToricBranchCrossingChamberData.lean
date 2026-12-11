import Uniruledness.AbelianCover.ToricBranchArrangementCrossings
import Uniruledness.AbelianCover.ToricBranchMeridianChambers
import Uniruledness.AbelianCover.ToricBranchMovingCircleBidisk

/-!
# Choosing real meridians on either side of each actual crossing
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology
open scoped Topology

noncomputable section

set_option maxRecDepth 3072 in
set_option maxHeartbeats 25000000 in
/-- Explicit regular meridian parameters at the seven chamber points. -/
def toricBranchChamberParameters (i : Fin 4) (j : Fin 7) : ToricBranchMeridianParameters i :=
  ⟨((toricBranchCrossingChamberPoint j : ℝ), 1 / 100), by
    constructor
    · norm_num
    · intro k hk
      fin_cases i <;> fin_cases k <;> norm_num at hk <;> fin_cases j <;>
        norm_num [toricBranchCrossingChamberPoint, toricBranchArrangementRealPuncture,
          toricBranchArrangementSlope, toricBranchArrangementOffset]⟩

theorem toricBranchCrossingCollision_eq_of_labels (j : Fin 6) (i k : Fin 4)
    (hLabels : toricBranchCrossingLabels j = (i, k) ∨ toricBranchCrossingLabels j = (k, i)) :
    toricBranchArrangementCollision i k = toricBranchCrossingAbscissa j := by
  have h := (toricBranchCrossingAbscissa_eq_labeled_collision j).symm
  rcases hLabels with hLabels | hLabels
  · simpa only [hLabels] using h
  · rw [hLabels] at h
    exact (toricBranchArrangementCollision_symm _ _).trans h

theorem toricBranchChamber_subinterval_no_collision (j : Fin 6) (i : Fin 4) {a b : ℝ}
    (ha : (toricBranchCrossingChamberPoint j.castSucc : ℝ) ≤ a)
    (hb : b ≤ (toricBranchCrossingChamberPoint j.succ : ℝ))
    (hSide : b < (toricBranchCrossingAbscissa j : ℝ) ∨ (toricBranchCrossingAbscissa j : ℝ) < a) :
    ∀ k, k ≠ i → (toricBranchArrangementCollision i k : ℝ) ∉ Icc a b := by
  intro k hik h
  have hlo : toricBranchCrossingChamberPoint j.castSucc ≤ toricBranchArrangementCollision i k := by
    exact_mod_cast ha.trans h.1
  have hhi : toricBranchArrangementCollision i k ≤ toricBranchCrossingChamberPoint j.succ := by
    exact_mod_cast h.2.trans hb
  have hLabels := (toricBranchCrossingChamber_contains_collision_iff j i k hik.symm).mp ⟨hlo, hhi⟩
  have hEq := congrArg (fun r : ℚ => (r : ℝ)) (toricBranchCrossingCollision_eq_of_labels j i k hLabels)
  rcases hSide with hSide | hSide
  · exact (not_le_of_gt hSide) (hEq ▸ h.2)
  · exact (not_le_of_gt hSide) (hEq ▸ h.1)

private theorem realPunctures_distinct_between_crossingChamberPoints (j : Fin 6)
    {x : ℝ} (hL : (toricBranchCrossingChamberPoint j.castSucc : ℝ) ≤ x)
    (hR : x ≤ (toricBranchCrossingChamberPoint j.succ : ℝ))
    (hx : x ≠ (toricBranchCrossingAbscissa j : ℝ)) (i k : Fin 4) (hik : i ≠ k) :
    toricBranchArrangementRealPuncture i x ≠ toricBranchArrangementRealPuncture k x := by
  intro hEq
  have h := (toricBranchArrangementRealPuncture_eq_iff_collision hik x).mp hEq
  have hL' : toricBranchCrossingChamberPoint j.castSucc ≤ toricBranchArrangementCollision i k := by
    rw [h] at hL
    exact_mod_cast hL
  have hR' : toricBranchArrangementCollision i k ≤ toricBranchCrossingChamberPoint j.succ := by
    rw [h] at hR
    exact_mod_cast hR
  have hLabeled := (toricBranchCrossingChamber_contains_collision_iff j i k hik).mp ⟨hL', hR'⟩
  exact hx (h.trans (congrArg (fun r : ℚ => (r : ℝ)) (toricBranchCrossingCollision_eq_of_labels j i k hLabeled)))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 26000000 in
/-- On either side of each crossing, the two isolated circles can be
chosen within any prescribed crossing bidisk. -/
theorem toricBranchCrossing_exists_nearby_parameters (j : Fin 6) (i k : Fin 4)
    (hik : i ≠ k) (hLabels : toricBranchCrossingLabels j = (i, k) ∨ toricBranchCrossingLabels j = (k, i))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ x₀ x₁ : ℝ,
      ((toricBranchCrossingChamberPoint j.castSucc : ℝ) < x₀ ∧
        x₀ < (toricBranchCrossingAbscissa j : ℝ)) ∧
      ((toricBranchCrossingAbscissa j : ℝ) < x₁ ∧
        x₁ < (toricBranchCrossingChamberPoint j.succ : ℝ)) ∧
      ∀ x ∈ ({x₀, x₁} : Set ℝ),
        (∃ p : ToricBranchMeridianParameters i, p.val.1 = x ∧ ToricMovingCircleInBidisk i k p ρ) ∧
        (∃ q : ToricBranchMeridianParameters k, q.val.1 = x ∧ ToricMovingCircleInBidisk k i q ρ) := by
  let c : ℝ := toricBranchCrossingAbscissa j
  let l : ℝ := toricBranchCrossingChamberPoint j.castSucc
  let r : ℝ := toricBranchCrossingChamberPoint j.succ
  let d (x : ℝ) := toricBranchArrangementRealPuncture i x - toricBranchArrangementRealPuncture k x
  have hC : d c = 0 := by
    apply sub_eq_zero.mpr
    apply (toricBranchArrangementRealPuncture_eq_iff_collision hik c).mpr
    exact congrArg (fun r : ℚ => (r : ℝ)) (toricBranchCrossingCollision_eq_of_labels j i k hLabels).symm
  have hl : l < c := by
    change (toricBranchCrossingChamberPoint j.castSucc : ℝ) < (toricBranchCrossingAbscissa j : ℝ)
    exact_mod_cast (toricBranchCrossingAbscissa_between_chamberPoints j).1
  have hr : c < r := by
    change (toricBranchCrossingAbscissa j : ℝ) < (toricBranchCrossingChamberPoint j.succ : ℝ)
    exact_mod_cast (toricBranchCrossingAbscissa_between_chamberPoints j).2
  have hD : Continuous d := by
    unfold d toricBranchArrangementRealPuncture
    fun_prop
  have hNear : ∀ᶠ x in 𝓝 c, x ∈ Ioo l r ∧ |d x| < ρ := by
    apply ((isOpen_Ioo : IsOpen (Ioo l r)).eventually_mem ⟨hl, hr⟩).and
    have hc : c ∈ {x | |d x| < ρ} := by
      change |d c| < ρ
      rwa [hC, abs_zero]
    exact (isOpen_lt hD.abs continuous_const).eventually_mem hc
  obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  let x₀ := c - ε / 2
  let x₁ := c + ε / 2
  have hx₀ : x₀ ∈ Metric.ball c ε := by
    rw [Metric.mem_ball, Real.dist_eq, show x₀ - c = -(ε / 2) by dsimp [x₀]; ring, abs_neg,
      abs_of_pos (by positivity : 0 < ε / 2)]
    linarith
  have hx₁ : x₁ ∈ Metric.ball c ε := by
    rw [Metric.mem_ball, Real.dist_eq, show x₁ - c = ε / 2 by dsimp [x₁]; ring,
      abs_of_pos (by positivity : 0 < ε / 2)]
    linarith
  have hc₀ : x₀ < c := by dsimp [x₀]; linarith
  have hc₁ : c < x₁ := by dsimp [x₁]; linarith
  refine ⟨x₀, x₁, ⟨(hBall _ hx₀).1.1, hc₀⟩, ⟨hc₁, (hBall _ hx₁).1.2⟩, ?_⟩
  intro x hx
  have hBand : x ∈ Ioo l r ∧ |d x| < ρ := by
    rcases hx with hx | hx
    · subst x
      exact hBall _ hx₀
    · have hx' : x = x₁ := hx
      subst x
      exact hBall _ hx₁
  have hNe : x ≠ c := by
    rcases hx with hx | hx
    · subst x
      exact hc₀.ne
    · have hx' : x = x₁ := hx
      subst x
      exact hc₁.ne'
  have hDistinct (a b : Fin 4) (hab : a ≠ b) :
      toricBranchArrangementRealPuncture a x ≠ toricBranchArrangementRealPuncture b x :=
    realPunctures_distinct_between_crossingChamberPoints j hBand.1.1.le hBand.1.2.le hNe a b hab
  obtain ⟨p, hp, hpR⟩ := toricBranchMeridianParameters_exists_radius_lt i x
    (fun a ha => hDistinct i a ha.symm) (sub_pos.mpr hBand.2)
  obtain ⟨q, hq, hqR⟩ := toricBranchMeridianParameters_exists_radius_lt k x
    (fun a ha => hDistinct k a ha.symm) (sub_pos.mpr hBand.2)
  refine ⟨⟨p, hp, ?_⟩, ⟨q, hq, ?_⟩⟩
  · rw [ToricMovingCircleInBidisk, hp]
    change |d x| + p.val.2 < ρ
    linarith
  · rw [ToricMovingCircleInBidisk, hq, abs_sub_comm]
    change |d x| + q.val.2 < ρ
    linarith

end

end Uniruledness.AbelianCover
