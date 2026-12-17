import Uniruledness.AbelianCover.SeparableHeightTubeCancellation
import Uniruledness.AbelianCover.SlowSmoothTransition

/-! A universal bound on the longitudinal perturbation
relative to the squared tube radius guarantees a suitable
transverse cutoff. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

/-- Rescaling a single smooth transition gives a radial
cutoff with derivative bounded by a universal constant
divided by its support radius in the squared norm variable. -/
theorem exists_quantitative_transverse_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ χ 0 = 1 ∧
      (∀ s ≥ r, χ s = 0) ∧ ∀ s, |deriv χ s| ≤ C / r := by
  obtain ⟨C, τ, hC, hτ, _, hτ₀, hτ₁, hDerivative⟩ :=
    exists_slow_smooth_transition (η := 1) zero_lt_one
  refine ⟨C, hC, fun r hr => ?_⟩
  let χ (s : ℝ) := 1 - τ (C / r * s)
  have hχ : ContDiff ℝ ∞ χ :=
    contDiff_const.sub (hτ.comp (contDiff_const.mul contDiff_id))
  refine ⟨χ, hχ, by simp [χ, hτ₀ 0 le_rfl], ?_, ?_⟩
  · intro s hs
    have hBound : C ≤ C / r * s := by
      calc
        C = C / r * r := (div_mul_cancel₀ C hr.ne').symm
        _ ≤ C / r * s := mul_le_mul_of_nonneg_left hs (div_nonneg hC.le hr.le)
    simp [χ, hτ₁ _ hBound]
  · intro s
    have hi : HasDerivAt (fun t : ℝ => C / r * t) (C / r) s := by
      have hd := (hasDerivAt_id s).const_mul (C / r)
      rw [mul_one] at hd
      exact hd
    have ht := (hτ.differentiable (by simp) (C / r * s)).hasDerivAt.comp s hi
    have he : deriv χ s = -(deriv τ (C / r * s) * (C / r)) := (ht.const_sub 1).deriv
    rw [he, abs_neg, abs_mul, abs_of_pos (div_pos hC hr)]
    exact mul_le_of_le_one_left (div_nonneg hC.le hr.le) (hDerivative (C / r * s)).1

variable {E V D : Type*} {M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ
private abbrev S := Model (ℝ × (E × V))

/-- For a separable height chart of squared transverse
radius `r`, a longitudinal replacement smaller than a
universal multiple of `r` removes all critical points in
the chart region if its longitudinal derivative is regular. -/
theorem exists_quantitative_separable_morse_tube_cancellation :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : M → ℝ), ContMDiff (Model D) R ∞ f →
      ∀ (T : OpenPartialHomeomorph (ℝ × (E × V)) M),
      ContMDiffOn (S (E := E) (V := V)) (Model D) ∞ T T.source →
      ContMDiffOn (Model D) (S (E := E) (V := V)) ∞ T.symm T.target →
      ∀ l u r : ℝ, 0 < r →
      Icc l u ×ˢ {w : E × V | morseTransverseRadiusSq w ≤ r} ⊆ T.source →
      ∀ h β : ℝ → ℝ, ContDiff ℝ ∞ h → ContDiff ℝ ∞ β →
      (∀ z ∈ T.source, f (T z) = h z.1 + quadraticMorseFunction z.2) →
      (∀ t ∉ Icc l u, β t = 0) →
      (∀ t ∈ Icc l u, |β t| < r / C ∧ deriv h t + deriv β t ≠ 0) →
      let K := T '' (Icc l u ×ˢ {w : E × V | morseTransverseRadiusSq w ≤ r})
      ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ EqOn g f Kᶜ ∧
        {x | mfderiv (Model D) R g x = 0} = {x | mfderiv (Model D) R f x = 0} \ K := by
  obtain ⟨C, hC, hCutoff⟩ := exists_quantitative_transverse_cutoff
  refine ⟨C, hC, ?_⟩
  intro f hf T hT hTi l u r hr hDomain h β hh hβ hProfile hβSupp hSmall
  obtain ⟨χ, hχ, hχ₀, hχSupp, hBound⟩ := hCutoff r hr
  refine exists_remove_critical_points_in_separable_height_tube hf T hT hTi hDomain
    h β χ hh hβ hχ hProfile hβSupp (fun s hs => hχSupp s hs.le) hχ₀ ?_
    (fun t ht => (hSmall t ht).2)
  intro t ht s _
  rw [abs_mul]
  calc
    |β t| * |deriv χ s| ≤ |β t| * (C / r) := mul_le_mul_of_nonneg_left (hBound s) (abs_nonneg _)
    _ < (r / C) * (C / r) := mul_lt_mul_of_pos_right (hSmall t ht).1 (div_pos hC hr)
    _ = 1 := by field_simp

end

end Uniruledness.AbelianCover
