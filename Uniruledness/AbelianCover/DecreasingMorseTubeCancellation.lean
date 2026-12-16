import Uniruledness.AbelianCover.SmallOscillationMorseTubeCancellation

/-! Cancellation with the decreasing longitudinal profile
that occurs when opposite ends run past the two Morse
critical heights. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E V D : Type*} {M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ
private abbrev S := Model (ℝ × (E × V))

/-- For a small-oscillation separable tube with decreasing
endpoint germs and decreasing endpoint values, replace the
longitudinal profile by a strictly decreasing profile. The
critical points in the tube are removed by one compactly
supported perturbation. -/
theorem exists_cancel_separable_morse_tube_of_decreasing_ends :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : M → ℝ), ContMDiff (Model D) R ∞ f →
      ∀ (T : OpenPartialHomeomorph (ℝ × (E × V)) M),
      ContMDiffOn (S (E := E) (V := V)) (Model D) ∞ T T.source →
      ContMDiffOn (Model D) (S (E := E) (V := V)) ∞ T.symm T.target →
      ∀ l u r : ℝ, l < u → 0 < r →
      Icc l u ×ˢ {w : E × V | morseTransverseRadiusSq w ≤ r} ⊆ T.source →
      ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h →
      (∀ z ∈ T.source, f (T z) = h z.1 + quadraticMorseFunction z.2) →
      h u < h l → deriv h l < 0 → deriv h u < 0 →
      ∀ lo hi : ℝ, hi - lo < r / C → (∀ t ∈ Icc l u, h t ∈ Icc lo hi) →
      let K := T '' (Icc l u ×ˢ {w : E × V | morseTransverseRadiusSq w ≤ r})
      ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ EqOn g f Kᶜ ∧
        {x | mfderiv (Model D) R g x = 0} = {x | mfderiv (Model D) R f x = 0} \ K := by
  obtain ⟨C, hC, hCancel⟩ := exists_quantitative_separable_morse_tube_cancellation
    (E := E) (V := V) (D := D) (M := M)
  refine ⟨C, hC, ?_⟩
  intro f hf T hT hTi l u r hlu hr hDomain h hh hProfile hOrder hl hu lo hi hSize hRange
  have hNegRange (t : ℝ) (ht : t ∈ Icc l u) : (-h) t ∈ Icc (-hi) (-lo) :=
    ⟨neg_le_neg (hRange t ht).2, neg_le_neg (hRange t ht).1⟩
  obtain ⟨β, hβ, hβSupp, hβData⟩ :=
    exists_smooth_monotone_height_replacement hh.neg hlu (neg_lt_neg hOrder)
      (by change 0 < deriv (-h) l; rw [deriv.neg]; exact neg_pos.mpr hl)
      (by change 0 < deriv (-h) u; rw [deriv.neg]; exact neg_pos.mpr hu) hNegRange
  refine hCancel f hf T hT hTi l u r hr hDomain h (-β) hh hβ.neg hProfile ?_ ?_
  · intro t ht
    simp [hβSupp t ht]
  · intro t ht
    obtain ⟨hAmp, hDer⟩ := hβData t ht
    have hAmp' : |β t| ≤ hi - lo := by linarith
    change 0 < deriv (-h) t + deriv β t at hDer
    rw [deriv.neg] at hDer
    refine ⟨(show |(-β) t| = |β t| from abs_neg _).trans_lt (hAmp'.trans_lt hSize), ?_⟩
    rw [deriv.neg]
    linarith

end

end Uniruledness.AbelianCover
