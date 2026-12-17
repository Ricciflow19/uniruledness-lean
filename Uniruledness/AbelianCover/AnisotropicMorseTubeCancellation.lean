import Uniruledness.AbelianCover.AnisotropicSeparableMorseHeight
import Uniruledness.AbelianCover.CompactChartHeightPerturbation
import Uniruledness.AbelianCover.SlowSmoothTransition

/-! A lowering requires a width bound only in the negative
transverse space. The positive cutoff can be arbitrarily narrow. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E V D M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev J (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev R := J ℝ

set_option maxHeartbeats 8000000 in
/-- For a nonpositive longitudinal perturbation, the bound on its
size depends only on the negative radius. -/
theorem exists_anisotropic_separable_morse_tube_lowering :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : M → ℝ), ContMDiff (J D) R ∞ f →
      ∀ (T : OpenPartialHomeomorph (ℝ × (E × V)) M),
      ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ T T.source →
      ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ T.symm T.target →
      ∀ l u rNegative rPositive : ℝ, 0 < rNegative → 0 < rPositive →
      Icc l u ×ˢ (closedBall (0 : E) rNegative ×ˢ closedBall (0 : V) rPositive) ⊆ T.source →
      ∀ h β : ℝ → ℝ, ContDiff ℝ ∞ h → ContDiff ℝ ∞ β →
      (∀ z ∈ T.source, f (T z) = h z.1 + quadraticMorseFunction z.2) →
      (∀ t ∉ Icc l u, β t = 0) →
      (∀ t ∈ Icc l u, -(rNegative ^ 2 / C) < β t ∧ β t ≤ 0 ∧ deriv h t + deriv β t ≠ 0) →
      let K := T '' (Icc l u ×ˢ (closedBall (0 : E) rNegative ×ˢ closedBall (0 : V) rPositive))
      ∃ g : M → ℝ, ContMDiff (J D) R ∞ g ∧ IsCompact K ∧ EqOn g f Kᶜ ∧
        (∀ x ∈ K, f x + β (T.symm x).1 ≤ g x ∧ g x ≤ f x) ∧
        {x | mfderiv (J D) R g x = 0} = {x | mfderiv (J D) R f x = 0} \ K := by
  obtain ⟨C, hC, hBound⟩ := smoothTransition_derivatives_bounded
  refine ⟨C, hC, ?_⟩
  intro f hf T hT hTi l u rNegative rPositive hrNeg hrPos hDomain h β hh hβ hProfile hβSupp hSmall
  dsimp only
  let A := Icc l u ×ˢ (closedBall (0 : E) rNegative ×ˢ closedBall (0 : V) rPositive)
  let K := T '' A
  let a := (rNegative ^ 2)⁻¹
  let b := (rPositive ^ 2)⁻¹
  let χ (s : ℝ) := 1 - Real.smoothTransition s
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub Real.smoothTransition.contDiff
  have hχ₀ : χ 0 = 1 := by simp [χ]
  have hχAnti : Antitone χ := fun _ _ h => sub_le_sub_left (Real.smoothTransition.monotone h) _
  have hχSupp (s : ℝ) (hs : 1 ≤ s) : χ s = 0 := by simp [χ, Real.smoothTransition.one_of_one_le hs]
  have hχBound (s : ℝ) : |deriv χ s| ≤ C := by
    have hSmooth : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have he := ((hSmooth.differentiable (by simp) s).hasDerivAt.const_sub 1).deriv
    change deriv χ s = -deriv Real.smoothTransition s at he
    rw [he, abs_neg]
    exact (hBound s).1
  have ha : 0 < a := inv_pos.mpr (sq_pos_of_pos hrNeg)
  have hb : 0 < b := inv_pos.mpr (sq_pos_of_pos hrPos)
  let Δ (z : ℝ × (E × V)) := β z.1 * χ (scaledMorseTransverseRadiusSq a b z.2)
  have hΔ : ContDiff ℝ ∞ Δ :=
    (hβ.comp contDiff_fst).mul (hχ.comp ((contDiff_scaledMorseTransverseRadiusSq a b).comp contDiff_snd))
  have hχOutside (w : E × V) (hw : w ∉ closedBall (0 : E) rNegative ×ˢ closedBall (0 : V) rPositive) :
      1 ≤ scaledMorseTransverseRadiusSq a b w := by
    by_cases hx : ‖w.1‖ ≤ rNegative
    · have hy : rPositive < ‖w.2‖ := lt_of_not_ge fun hy => hw
        ⟨mem_closedBall_zero_iff.mpr hx, mem_closedBall_zero_iff.mpr hy⟩
      have hY : rPositive ^ 2 ≤ ‖w.2‖ ^ 2 := pow_le_pow_left₀ hrPos.le hy.le _
      have hY' : 1 ≤ b * ‖w.2‖ ^ 2 :=
        ((inv_mul_cancel₀ (sq_pos_of_pos hrPos).ne').symm.le).trans (mul_le_mul_of_nonneg_left hY hb.le)
      exact hY'.trans (le_add_of_nonneg_left (mul_nonneg ha.le (sq_nonneg _)))
    · have hX : rNegative ^ 2 ≤ ‖w.1‖ ^ 2 := pow_le_pow_left₀ hrNeg.le (le_of_not_ge hx) _
      have hX' : 1 ≤ a * ‖w.1‖ ^ 2 :=
        ((inv_mul_cancel₀ (sq_pos_of_pos hrNeg).ne').symm.le).trans (mul_le_mul_of_nonneg_left hX ha.le)
      exact hX'.trans (le_add_of_nonneg_right (mul_nonneg hb.le (sq_nonneg _)))
  have hZ (z : ℝ × (E × V)) (hz : z ∉ A) : Δ z = 0 := by
    by_cases ht : z.1 ∈ Icc l u
    · have hw : z.2 ∉ closedBall (0 : E) rNegative ×ˢ closedBall (0 : V) rPositive := fun he => hz ⟨ht, he⟩
      simp only [Δ, hχSupp _ (hχOutside _ hw), mul_zero]
    · simp only [Δ, hβSupp _ ht, zero_mul]
  obtain ⟨g, hg, hK, hFixed, hChart⟩ :=
    exists_compact_chart_height_perturbation hf T hTi (isCompact_Icc.prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))) hDomain Δ hΔ hZ
  have hInChart (z : ℝ × (E × V)) (hz : z ∈ T.source) :
      g (T z) = scaledCutoffMorseHeight a b h β χ z := by
    rw [hChart z hz, hProfile z hz]
    rfl
  have hRegular (x : M) (hx : x ∈ K) : mfderiv (J D) R g x ≠ 0 := by
    obtain ⟨z, hz, rfl⟩ := hx
    have hzT := hDomain hz
    have hNear : g ∘ T =ᶠ[𝓝 z] scaledCutoffMorseHeight a b h β χ :=
      (T.open_source.eventually_mem hzT).mono hInChart
    have hSize := hSmall z.1 hz.1
    let s := scaledMorseTransverseRadiusSq a b z.2
    have hEst : β z.1 * deriv χ s * a < 1 := by
      have hAbs : |β z.1| < rNegative ^ 2 / C := by rw [abs_of_nonpos hSize.2.1]; linarith [hSize.1]
      calc
        β z.1 * deriv χ s * a ≤ |β z.1| * C * a := by
          apply mul_le_mul_of_nonneg_right _ ha.le
          exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hχBound s) (abs_nonneg _))
        _ < (rNegative ^ 2 / C) * C * a := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hAbs hC) ha
        _ = 1 := by dsimp [a]; field_simp
    intro he
    have hd := (fderiv_smooth_openChart_eq_zero_iff_mfderiv_eq_zero hg T.symm hTi hT (T.map_source hzT)).mpr he
    change fderiv ℝ (g ∘ T) (T.symm (T z)) = 0 at hd
    rw [T.left_inv hzT, hNear.fderiv_eq] at hd
    exact fderiv_scaledCutoffMorseHeight_ne_zero_of_lowering hb.le (hh.differentiable (by simp))
      (hβ.differentiable (by simp)) (hχ.differentiable (by simp)) hχ₀ z hSize.2.1
      hχAnti.deriv_nonpos hEst hSize.2.2 hd
  refine ⟨g, hg, hK, hFixed, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hβ' := (hSmall z.1 hz.1).2.1
    rw [T.left_inv (hDomain hz), hChart z (hDomain hz)]
    have hχN : 0 ≤ χ (scaledMorseTransverseRadiusSq a b z.2) :=
      sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have hχL : χ (scaledMorseTransverseRadiusSq a b z.2) ≤ 1 :=
      sub_le_self _ (Real.smoothTransition.nonneg _)
    change f (T z) + β z.1 ≤ f (T z) + Δ z ∧ f (T z) + Δ z ≤ f (T z)
    exact ⟨by dsimp [Δ]; linarith [mul_le_mul_of_nonpos_left hχL hβ'],
      by dsimp [Δ]; linarith [mul_nonpos_of_nonpos_of_nonneg hβ' hχN]⟩
  · ext x
    change mfderiv (J D) R g x = 0 ↔ mfderiv (J D) R f x = 0 ∧ x ∉ K
    by_cases hx : x ∈ K
    · exact ⟨fun he => (hRegular x hx he).elim, fun he => (he.2 hx).elim⟩
    · have he : g =ᶠ[𝓝 x] f := (hK.isClosed.isOpen_compl.eventually_mem hx).mono hFixed
      rw [he.mfderiv_eq]
      exact ⟨fun h => ⟨h, hx⟩, And.left⟩

end

end Uniruledness.AbelianCover
