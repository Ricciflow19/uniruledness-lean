import Uniruledness.AbelianCover.ToricLaurentRadiusBounds

/-!
# Summable coefficient bounds between nearby contour radii
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

private theorem power_rescale {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℤ) :
    b ^ n = (if 0 ≤ n then c else a) ^ n *
      (if 0 ≤ n then b / c else a / b) ^ n.natAbs := by
  by_cases hn : 0 ≤ n
  · rw [ite_eq_left hn, ite_eq_left hn, ← Int.natAbs_of_nonneg hn, zpow_natCast, zpow_natCast,
      Int.natAbs_natCast, ← mul_pow, mul_comm c, div_mul_cancel₀ _ hc.ne']
  · have hn' : n = -(n.natAbs : ℤ) := by
      have h := Int.ofNat_natAbs_of_nonpos (show n ≤ 0 by omega)
      omega
    rw [ite_eq_right hn, ite_eq_right hn, hn', zpow_neg, zpow_neg, zpow_natCast,
      zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, div_pow]
    field_simp [pow_ne_zero _ ha.ne', pow_ne_zero _ hb.ne']

private theorem summable_int_natAbs_pow {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    Summable (fun n : ℤ => q ^ n.natAbs) := by
  have h := summable_geometric_of_lt_one hq hq'
  exact Summable.of_nat_of_neg (by simpa using h) (by simpa using h)

private def rayEquiv : Ray ≃ ℤ × (ℤ × ℤ) where
  toFun m := (m.x, m.y, m.z)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 7500000 in
/-- The polyradius estimate gives absolute convergence at every
coordinate polyradius strictly between the bounding contours. -/
theorem toricLaurent_summable_at_radius_between {E : Type*} [NormedAddCommGroup E]
    (a : Ray → E) {l r R : Fin 3 → ℝ}
    (h₀ : ∀ j, 0 < l j) (hL : ∀ j, l j < r j) (hR : ∀ j, r j < R j)
    (hBound : ∀ s : Fin 3 → Bool, ∃ M : ℝ, ∀ m,
      ‖a m‖ * toricLaurentRadiusWeight (fun j => if s j then R j else l j) m ≤ M) :
    Summable (fun m => ‖a m‖ * toricLaurentRadiusWeight r m) := by
  classical
  let τ (j : Fin 3) := max (r j / R j) (l j / r j)
  have hPos (j : Fin 3) : 0 < r j := (h₀ j).trans (hL j)
  have hPos' (j : Fin 3) : 0 < R j := (hPos j).trans (hR j)
  have hτ (j : Fin 3) : 0 ≤ τ j :=
    (div_nonneg (hPos j).le (hPos' j).le).trans (le_max_left _ _)
  have hτ' (j : Fin 3) : τ j < 1 := max_lt_iff.mpr
    ⟨(div_lt_one (hPos' j)).mpr (hR j), (div_lt_one (hPos j)).mpr (hL j)⟩
  let g (j : Fin 3) (n : ℤ) := τ j ^ n.natAbs
  have hg (j : Fin 3) : Summable (g j) := summable_int_natAbs_pow (hτ j) (hτ' j)
  have hgn (j : Fin 3) (k : ℤ) : 0 ≤ g j k := pow_nonneg (hτ j) _
  have hG : Summable (fun m : Ray => g 0 m.x * g 1 m.y * g 2 m.z) := by
    have h₂ := (hg 1).mul_of_nonneg (hg 2) (hgn 1) (hgn 2)
    have h₃ := (hg 0).mul_of_nonneg h₂ (hgn 0) (fun p => mul_nonneg (hgn 1 p.1) (hgn 2 p.2))
    simpa only [Function.comp_def, rayEquiv, Equiv.coe_fn_mk, mul_assoc] using
      (rayEquiv.summable_iff.mpr h₃)
  choose M hM using hBound
  let B := ∑ s : Fin 3 → Bool, max 0 (M s)
  apply (hG.mul_left B).of_nonneg_of_le
  · intro m
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg
      (zpow_nonneg (hPos 0).le _) (zpow_nonneg (hPos 1).le _)) (zpow_nonneg (hPos 2).le _))
  · intro m
    let s (j : Fin 3) := decide (0 ≤ (![m.x, m.y, m.z] : Fin 3 → ℤ) j)
    let t (j : Fin 3) := if s j then R j else l j
    have hT (j : Fin 3) : 0 < t j := by
      dsimp [t]
      split <;> first | exact hPos' j | exact h₀ j
    have hb (j : Fin 3) (k : ℤ) :
        r j ^ k ≤ (if 0 ≤ k then R j else l j) ^ k * g j k := by
      rw [power_rescale (h₀ j) (hPos j) (hPos' j) k]
      apply mul_le_mul_of_nonneg_left _ (zpow_nonneg (by split <;> first | exact (hPos' j).le | exact (h₀ j).le) _)
      apply pow_le_pow_left₀
      · split <;> exact div_nonneg (by first | exact (hPos j).le | exact (h₀ j).le)
          (by first | exact (hPos' j).le | exact (hPos j).le)
      · split
        · exact le_max_left _ _
        · exact le_max_right _ _
    have hx : r 0 ^ m.x ≤ t 0 ^ m.x * g 0 m.x := by
      by_cases h : 0 ≤ m.x <;> simpa [t, s, h] using hb 0 m.x
    have hy : r 1 ^ m.y ≤ t 1 ^ m.y * g 1 m.y := by
      by_cases h : 0 ≤ m.y <;> simpa [t, s, h] using hb 1 m.y
    have hz : r 2 ^ m.z ≤ t 2 ^ m.z * g 2 m.z := by
      by_cases h : 0 ≤ m.z <;> simpa [t, s, h] using hb 2 m.z
    have hxy := mul_le_mul hx hy (zpow_nonneg (hPos 1).le _)
      (mul_nonneg (zpow_nonneg (hT 0).le _) (hgn 0 _))
    have hxyz := mul_le_mul hxy hz (zpow_nonneg (hPos 2).le _)
      (mul_nonneg (mul_nonneg (zpow_nonneg (hT 0).le _) (hgn 0 _))
        (mul_nonneg (zpow_nonneg (hT 1).le _) (hgn 1 _)))
    have hB : M s ≤ B := (le_max_right 0 (M s)).trans
      (Finset.single_le_sum (fun s _ => le_max_left 0 (M s)) (Finset.mem_univ s))
    calc
      _ ≤ ‖a m‖ * ((t 0 ^ m.x * g 0 m.x) * (t 1 ^ m.y * g 1 m.y) * (t 2 ^ m.z * g 2 m.z)) :=
        mul_le_mul_of_nonneg_left hxyz (norm_nonneg _)
      _ = (‖a m‖ * toricLaurentRadiusWeight t m) * (g 0 m.x * g 1 m.y * g 2 m.z) := by
        unfold toricLaurentRadiusWeight
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hM s m).trans hB)
        (mul_nonneg (mul_nonneg (hgn 0 _) (hgn 1 _)) (hgn 2 _))

end

end Uniruledness.AbelianCover
