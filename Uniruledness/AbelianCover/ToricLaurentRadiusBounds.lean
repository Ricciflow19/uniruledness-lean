import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Uniruledness.AbelianCover.ToricSummableLaurentCechOne

/-!
# From polyradius coefficient bounds to convergent toric Laurent families
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

private theorem radial_power_rescale {r : ℝ} (hr : 0 < r) (n : ℤ) :
    r ^ n = (if 0 ≤ n then 2 * r else r / 2) ^ n * (1 / 2 : ℝ) ^ n.natAbs := by
  by_cases hn : 0 ≤ n
  · rw [ite_eq_left hn, ← Int.natAbs_of_nonneg hn, zpow_natCast, zpow_natCast, Int.natAbs_natCast, ← mul_pow]
    congr 1
    ring
  · have hn' : n = -(n.natAbs : ℤ) := by
      have h := Int.ofNat_natAbs_of_nonpos (show n ≤ 0 by omega)
      omega
    rw [ite_eq_right hn, hn', zpow_neg, zpow_neg, zpow_natCast,
      zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    simp only [div_pow, one_pow]
    rw [inv_div]
    field_simp [pow_ne_zero _ hr.ne', pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]

private def radialGeometric (n : ℤ) : ℝ := (1 / 2 : ℝ) ^ n.natAbs

private theorem radialGeometric_summable : Summable radialGeometric := by
  have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact Summable.of_nat_of_neg
    (by simpa [radialGeometric] using h)
    (by simpa [radialGeometric] using h)

private def rayCoordinatesEquiv : Ray ≃ ℤ × (ℤ × ℤ) where
  toFun m := (m.x, m.y, m.z)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem toricGeometric_summable :
    Summable (fun m : Ray => radialGeometric m.x * radialGeometric m.y * radialGeometric m.z) := by
  have hg (n : ℤ) : 0 ≤ radialGeometric n := by unfold radialGeometric; positivity
  have h₂ := radialGeometric_summable.mul_of_nonneg radialGeometric_summable hg hg
  have h₃ := radialGeometric_summable.mul_of_nonneg h₂ hg (fun p => mul_nonneg (hg p.1) (hg p.2))
  simpa only [Function.comp_def, rayCoordinatesEquiv, Equiv.coe_fn_mk, mul_assoc] using
    ((rayCoordinatesEquiv.summable_iff).mpr h₃)

set_option maxHeartbeats 5700000 in
/-- Bounds from every coordinate polyradius imply absolute convergence
on each fixed polytorus. The positive and negative directions may choose
their larger or smaller contour radii independently. -/
theorem toricLaurentNormallySummable_of_radius_bound {E : Type*} [NormedAddCommGroup E]
    (a : Ray → E)
    (hBound : ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) →
      ∃ M : ℝ, ∀ m, ‖a m‖ * toricLaurentRadiusWeight r m ≤ M) :
    ToricLaurentNormallySummable a := by
  intro r hr
  let R (s : Fin 3 → Bool) (j : Fin 3) : ℝ := if s j then 2 * r j else r j / 2
  have hR (s : Fin 3 → Bool) (j : Fin 3) : 0 < R s j := by
    dsimp [R]
    split
    · exact mul_pos (by norm_num) (hr j)
    · exact div_pos (hr j) (by norm_num)
  choose C hC using fun s : Fin 3 → Bool => hBound (R s) (hR s)
  let M := ∑ s : Fin 3 → Bool, max 0 (C s)
  apply (toricGeometric_summable.mul_left M).of_nonneg_of_le
  · intro m
    exact mul_nonneg (norm_nonneg _) (mul_nonneg
      (mul_nonneg (zpow_nonneg (hr 0).le _) (zpow_nonneg (hr 1).le _)) (zpow_nonneg (hr 2).le _))
  · intro m
    let s (j : Fin 3) := decide (0 ≤ (![m.x, m.y, m.z] : Fin 3 → ℤ) j)
    have h₀ : r 0 ^ m.x = R s 0 ^ m.x * radialGeometric m.x := by
      by_cases h : 0 ≤ m.x <;> simpa [R, s, radialGeometric, h] using radial_power_rescale (hr 0) m.x
    have h₁ : r 1 ^ m.y = R s 1 ^ m.y * radialGeometric m.y := by
      by_cases h : 0 ≤ m.y <;> simpa [R, s, radialGeometric, h] using radial_power_rescale (hr 1) m.y
    have h₂ : r 2 ^ m.z = R s 2 ^ m.z * radialGeometric m.z := by
      by_cases h : 0 ≤ m.z <;> simpa [R, s, radialGeometric, h] using radial_power_rescale (hr 2) m.z
    have hM : C s ≤ M := (le_max_right 0 (C s)).trans
      (Finset.single_le_sum (fun s _ => le_max_left 0 (C s)) (Finset.mem_univ s))
    have hGeom : 0 ≤ radialGeometric m.x * radialGeometric m.y * radialGeometric m.z := by
      unfold radialGeometric
      positivity
    calc
      ‖a m‖ * toricLaurentRadiusWeight r m =
          (‖a m‖ * toricLaurentRadiusWeight (R s) m) *
            (radialGeometric m.x * radialGeometric m.y * radialGeometric m.z) := by
        unfold toricLaurentRadiusWeight
        rw [h₀, h₁, h₂]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hC s m).trans hM) hGeom

end

end Uniruledness.AbelianCover
