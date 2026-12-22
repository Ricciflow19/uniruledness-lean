import Uniruledness.AbelianCover.SublevelPathConnectedByDescent
import Uniruledness.AbelianCover.ManifoldRegularHeightChart
import Uniruledness.AbelianCover.ProperMorseCriticalValuesOrderedByIndex

/-! A compact Morse band containing no minima cannot add
a component to a connected lower sublevel. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {ι M : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]

private abbrev J (ι : Type) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 4900000 in
/-- A regular point admits a short path of strictly
decreasing height. -/
theorem exists_strictly_descending_path_of_regular_point
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f) {p : M} (hp : mfderiv (J ι) R f p ≠ 0)
    {d : ℕ} (hDim : Fintype.card ι = d + 1) :
    ∃ γ : C(I, M), γ 0 = p ∧ ∀ t : I, 0 < t → f (γ t) < f p := by
  obtain ⟨c, hpC, hVal, _, _, hHeight⟩ := exists_manifoldRegularHeightChart f p hf hp hDim
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hpC))
  let P (t : I) : ℝ × (Fin d → ℝ) := (f p - (ρ / 2) * t.val, 0)
  have hP : Continuous P :=
    (continuous_const.sub (continuous_const.mul continuous_subtype_val)).prodMk continuous_const
  have hPC (t : I) : P t ∈ c.target := by
    apply hBall
    rw [hVal, mem_ball, dist_eq_norm]
    change max ‖f p - (ρ / 2) * t.val - f p‖ ‖(0 : Fin d → ℝ) - 0‖ < ρ
    have ht : (ρ / 2) * t.val ≤ ρ / 2 := mul_le_of_le_one_right (half_pos hρ).le t.property.2
    have h₀ : 0 ≤ (ρ / 2) * t.val := mul_nonneg (half_pos hρ).le t.property.1
    rw [sub_zero, norm_zero, max_lt_iff, Real.norm_eq_abs]
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, hρ⟩
  let γ : C(I, M) := ⟨c.symm ∘ P, continuousOn_univ.mp
    (c.continuousOn_symm.comp hP.continuousOn (fun t _ => hPC t))⟩
  have hStart : γ 0 = p := by
    change c.symm (f p - (ρ / 2) * 0, 0) = p
    rw [mul_zero, sub_zero, ← hVal, c.left_inv hpC]
  refine ⟨γ, hStart, fun t ht => ?_⟩
  have he := hHeight _ (c.map_target (hPC t))
  rw [c.right_inv (hPC t)] at he
  change f p - (ρ / 2) * t.val = f (γ t) at he
  rw [← he]
  exact sub_lt_self _ (mul_pos (half_pos hρ) ht)

set_option maxHeartbeats 6200000 in
/-- A Morse point of positive index admits a short path in
a negative chart direction with strictly decreasing height. -/
theorem exists_strictly_descending_path_of_positive_morse_index
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f) {p : M} (hp : mfderiv (J ι) R f p = 0)
    (hMorse : IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := ι) f p) 0).det)
    (hIdx : 0 < morseCriticalIndex («I» := ι) f p) :
    ∃ γ : C(I, M), γ 0 = p ∧ ∀ t : I, 0 < t → f (γ t) < f p := by
  obtain ⟨hH, c, hpC, h₀, _, _, hHeight⟩ := exists_manifoldSmoothMorseNormalForm_with_signature f p hf hp hMorse
  let H := morseTaylorMatrix (centeredMorseCoordinateFunction («I» := ι) f p) 0
  let C₀ := {i // morseNegativeEigenvalue H hH i}
  let E := EuclideanSpace ℝ C₀
  let V := EuclideanSpace ℝ {i // ¬ morseNegativeEigenvalue H hH i}
  have hRank : 0 < finrank ℝ E := hIdx.trans_eq (morseCriticalIndex_eq_finrank f p hH)
  have hCard : 0 < Fintype.card C₀ := by simpa [E, finrank_euclideanSpace] using hRank
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hCard
  let v : E := EuclideanSpace.single i 1
  have hv : ‖v‖ = 1 := by
    change ‖EuclideanSpace.single i (1 : ℝ)‖ = 1
    rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp
    (c.open_target.mem_nhds (h₀ ▸ c.map_source hpC))
  let q (t : I) : E × V := (((ρ / 2) * t.val) • v, 0)
  have hq : Continuous q :=
    ((continuous_const.mul continuous_subtype_val).smul continuous_const).prodMk continuous_const
  have hQC (t : I) : q t ∈ c.target := by
    apply hBall
    rw [mem_ball_zero_iff]
    change max ‖((ρ / 2) * t.val) • v‖ ‖(0 : V)‖ < ρ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (half_pos hρ).le t.property.1),
      hv, mul_one, norm_zero, max_lt_iff]
    exact ⟨(mul_le_of_le_one_right (half_pos hρ).le t.property.2).trans_lt (by linarith), hρ⟩
  let γ : C(I, M) := ⟨c.symm ∘ q, continuousOn_univ.mp
    (c.continuousOn_symm.comp hq.continuousOn (fun t _ => hQC t))⟩
  have hStart : γ 0 = p := by
    change c.symm (((ρ / 2) * 0) • v, 0) = p
    rw [mul_zero, zero_smul, ← show c p = (0, 0) from h₀, c.left_inv hpC]
  refine ⟨γ, hStart, fun t ht => ?_⟩
  have he := hHeight _ (c.map_target (hQC t))
  rw [c.right_inv (hQC t)] at he
  change f (γ t) = f p + quadraticMorseFunction (q t) at he
  rw [he]
  change f p + (‖(0 : V)‖^2 - ‖((ρ / 2) * t.val) • v‖^2) < f p
  rw [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), norm_smul, hv, mul_one, Real.norm_eq_abs,
    abs_of_pos (mul_pos (half_pos hρ) ht)]
  have hp' := sq_pos_of_pos (mul_pos (half_pos hρ) ht)
  linarith

/-- In a compact band whose critical points are Morse and
have positive index, connectedness of the lower sublevel
implies connectedness of the upper sublevel. -/
theorem isPathConnected_morse_sublevel_of_no_minima
    [LocallyPathConnectedSpace M]
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f) {a b : ℝ} (hab : a < b)
    (hK : IsCompact (f ⁻¹' Icc a b)) (hLow : IsPathConnected (f ⁻¹' Iic a))
    {d : ℕ} (hDim : Fintype.card ι = d + 1)
    (hMorse : ∀ p, f p ∈ Ioc a b → mfderiv (J ι) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := ι) f p) 0).det ∧
        0 < morseCriticalIndex («I» := ι) f p) :
    IsPathConnected (f ⁻¹' Iic b) := by
  apply isPathConnected_sublevel_of_compact_descending_band f hf.continuous hab hK hLow
  intro p hp
  by_cases h : mfderiv (J ι) R f p = 0
  · exact exists_strictly_descending_path_of_positive_morse_index f hf h (hMorse p hp h).1 (hMorse p hp h).2
  · exact exists_strictly_descending_path_of_regular_point f hf h hDim

end

end Uniruledness.AbelianCover
