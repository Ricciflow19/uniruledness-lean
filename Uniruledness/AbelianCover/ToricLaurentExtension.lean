import Uniruledness.AbelianCover.ComplexCoordinateSeries
import Uniruledness.AbelianCover.ToricLaurentExpansion
import Uniruledness.AbelianCover.ToricLaurentSupport

/-!
# Holomorphic sums of Laurent families with permitted support
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

private abbrev V := Fin 3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem zpow_le_of_negative {l r : ℝ} (hl : 0 < l) (h : l ≤ r) {n : ℤ} (hn : n < 0) :
    r ^ n ≤ l ^ n := by
  have hPow : l ^ (-n) ≤ r ^ (-n) := zpow_le_zpow_left₀ (by omega) hl.le h
  calc
    r ^ n = (r ^ (-n))⁻¹ := by rw [← zpow_neg, neg_neg]
    _ ≤ (l ^ (-n))⁻¹ := (inv_le_inv₀ (zpow_pos (hl.trans_le h) _) (zpow_pos hl _)).mpr hPow
    _ = l ^ n := by rw [← zpow_neg, neg_neg]

omit [CompleteSpace E] in
/-- A monomial times its coefficient is holomorphic on the coordinate
domain whenever its negative powers occur only in punctured coordinates. -/
theorem toricMonomialTerm_differentiableOn
    (J : Finset (Fin 3)) (a : Ray → E)
    (hSupport : ∀ m, a m ≠ 0 → ∀ i, i ∉ J → 0 ≤ toricLaurentExponent m i)
    (m : Ray) :
    DifferentiableOn ℂ (fun z : V => toricLaurentMonomial z m • a m) (puncturedCoordinates J) := by
  by_cases ha : a m = 0
  · simp only [ha, smul_zero]
    exact differentiableOn_const _
  intro z hz
  have h (i : Fin 3) : DifferentiableAt ℂ (fun z : V => z i ^ toricLaurentExponent m i) z := by
    have hi : z i ≠ 0 ∨ 0 ≤ toricLaurentExponent m i := by
      by_cases hJ : i ∈ J
      · exact Or.inl (hz i hJ)
      · exact Or.inr (hSupport m ha i hJ)
    exact ((hasDerivAt_zpow _ (z i) hi).differentiableAt).comp z
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).differentiableAt)
  exact (((h 0).mul (h 1)).mul (h 2)).smul_const (a m) |>.differentiableWithinAt

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A normally summable Laurent family extends across the coordinates
in which its supported exponents are nonnegative. -/
theorem toricLaurent_tsum_differentiableOn_of_support (J : Finset (Fin 3)) (a : Ray → E)
    (hSum : ToricLaurentNormallySummable a)
    (hSupport : ∀ m, a m ≠ 0 → ∀ i, i ∉ J → 0 ≤ toricLaurentExponent m i) :
    DifferentiableOn ℂ (fun z : V => ∑' m, toricLaurentMonomial z m • a m) (puncturedCoordinates J) := by
  apply differentiableOn_tsum_of_local_norm_bound (isOpen_puncturedCoordinates J)
    (toricMonomialTerm_differentiableOn J a hSupport)
  intro c hc
  let low (i : Fin 3) : ℝ := if i ∈ J then ‖c i‖ / 2 else 1
  let high (i : Fin 3) : ℝ := ‖c i‖ + 1
  let S : Set V := ⋂ i : Fin 3,
    (if i ∈ J then {z : V | low i < ‖z i‖} else univ) ∩ {z : V | ‖z i‖ < high i}
  have hLow (i : Fin 3) : 0 < low i := by
    dsimp only [low]
    split
    · exact div_pos (norm_pos_iff.mpr (hc i (by assumption))) (by norm_num)
    · exact zero_lt_one
  have hHigh (i : Fin 3) : 0 < high i := by dsimp [high]; positivity
  have hS : IsOpen S := by
    apply isOpen_iInter_of_finite
    intro i
    apply IsOpen.inter _ (isOpen_lt ((continuous_apply i).norm) continuous_const)
    split
    · exact isOpen_lt continuous_const ((continuous_apply i).norm)
    · exact isOpen_univ
  have hCS : c ∈ S := by
    apply mem_iInter.mpr
    intro i
    refine ⟨?_, ?_⟩
    · by_cases hi : i ∈ J
      · change c ∈ (if i ∈ J then {z : V | low i < ‖z i‖} else univ)
        rw [ite_eq_left hi]
        change low i < ‖c i‖
        have hpos := norm_pos_iff.mpr (hc i hi)
        simpa only [low, ite_eq_left hi] using half_lt_self hpos
      · simp [hi]
    · change ‖c i‖ < high i
      dsimp [high]
      linarith
  have hSU : S ⊆ puncturedCoordinates J := by
    intro z hz i hi
    have h := ((mem_iInter.mp hz) i).1
    rw [ite_eq_left hi] at h
    exact norm_pos_iff.mp ((hLow i).trans h)
  obtain ⟨R, hR, hRS⟩ := Metric.isOpen_iff.mp hS c hCS
  let r (s : Fin 3 → Bool) (i : Fin 3) := if s i then high i else low i
  have hr (s : Fin 3 → Bool) (i : Fin 3) : 0 < r s i := by
    dsimp only [r]
    split
    · exact hHigh i
    · exact hLow i
  let M (m : Ray) := ∑ s : Fin 3 → Bool, ‖a m‖ * toricLaurentRadiusWeight (r s) m
  have hM : Summable M := summable_sum (fun s _ => hSum (r s) (hr s))
  refine ⟨R, hR, hRS.trans hSU, M, hM, ?_⟩
  intro m z hz
  have hZ := hRS hz
  have hM₀ (s : Fin 3 → Bool) : 0 ≤ ‖a m‖ * toricLaurentRadiusWeight (r s) m :=
    mul_nonneg (norm_nonneg _) (mul_nonneg
      (mul_nonneg (zpow_nonneg (hr s 0).le _) (zpow_nonneg (hr s 1).le _)) (zpow_nonneg (hr s 2).le _))
  by_cases ha : a m = 0
  · rw [ha, smul_zero, norm_zero]
    exact Finset.sum_nonneg fun s _ => hM₀ s
  let s (i : Fin 3) : Bool := decide (0 ≤ toricLaurentExponent m i)
  have hP (i : Fin 3) : ‖z i‖ ^ toricLaurentExponent m i ≤ (r s i) ^ toricLaurentExponent m i := by
    have hZi := (mem_iInter.mp hZ) i
    by_cases hi : 0 ≤ toricLaurentExponent m i
    · have hTop : ‖z i‖ < high i := hZi.2
      simpa [r, s, hi] using zpow_le_zpow_left₀ hi (norm_nonneg (z i)) hTop.le
    · have hI : i ∈ J := by
        by_contra hJ
        exact hi (hSupport m ha i hJ)
      have hL := hZi.1
      rw [ite_eq_left hI] at hL
      have hL' : low i < ‖z i‖ := hL
      simpa [r, s, hi] using zpow_le_of_negative (hLow i) hL'.le (lt_of_not_ge hi)
  have hProduct : ‖toricLaurentMonomial z m‖ ≤ toricLaurentRadiusWeight (r s) m := by
    rw [toricLaurentMonomial, norm_mul, norm_mul, Complex.norm_zpow, Complex.norm_zpow, Complex.norm_zpow]
    exact mul_le_mul (mul_le_mul (hP 0) (hP 1) (zpow_nonneg (norm_nonneg _) _) (zpow_nonneg (hr s 0).le _))
      (hP 2) (zpow_nonneg (norm_nonneg _) _)
      (mul_nonneg (zpow_nonneg (hr s 0).le _) (zpow_nonneg (hr s 1).le _))
  rw [norm_smul, mul_comm]
  exact (mul_le_mul_of_nonneg_left hProduct (norm_nonneg _)).trans
    (Finset.single_le_sum (fun s _ => hM₀ s) (Finset.mem_univ s))

end

end Uniruledness.AbelianCover
