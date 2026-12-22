import Uniruledness.AbelianCover.CubicCotangentCharacterDescent

/-!
# Regular and logarithmic cotangent frames at a cubic branch
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

set_option maxHeartbeats 5100000 in
/-- The invariant cotangent character descends in the regular frame.
For a nonzero character one removes the corresponding root power
and uses the logarithmic normal frame on the branch complement. -/
theorem cubicCotangentCharacter_logFormula {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : Fin 3)
    {B : Set H} (hB : IsOpen B) {R : ℝ} (hR : 0 < R)
    {ω : H × ℂ → (H × ℂ) →L[ℂ] ℂ}
    (hω : DifferentiableOn ℂ ω (B ×ˢ closedBall 0 R))
    (hSmooth : ContDiffOn ℝ 1 ω (B ×ˢ closedBall 0 R))
    (hWeight : ∀ p ∈ B ×ˢ ball 0 R, ∀ j : Fin 3,
      (ω (p.1, ξ ^ (j : ℕ) * p.2)).comp (cubicCoordinateMultiplier (ξ ^ (j : ℕ))) =
        ξ ^ ((j : ℕ) * (a : ℕ)) • ω p) :
    ∃ (T : H × ℂ → H →L[ℂ] ℂ) (N : H × ℂ → ℂ),
      DifferentiableOn ℂ T (B ×ˢ ball 0 (R ^ 3)) ∧ DifferentiableOn ℂ N (B ×ˢ ball 0 (R ^ 3)) ∧
      ∀ p ∈ B ×ˢ ball 0 R, ∀ v : H × ℂ,
        (a = 0 →
          ω p v = T (p.1, p.2 ^ 3) v.1 + N (p.1, p.2 ^ 3) * (3 * p.2 ^ 2 * v.2)) ∧
        (a ≠ 0 → p.2 ≠ 0 →
          ω p v = p.2 ^ (a : ℕ) *
            (T (p.1, p.2 ^ 3) v.1 + N (p.1, p.2 ^ 3) * (3 * p.2 ^ 2 * v.2 / p.2 ^ 3))) := by
  obtain ⟨T, N, hT, hN, hFactor⟩ := cubicCotangentCharacterDescent hξ a hB hR hω hSmooth hWeight
  refine ⟨T, fun p => (3 : ℂ)⁻¹ * N p, hT, hN.const_mul _, ?_⟩
  intro p hp v
  constructor
  · intro ha
    rw [hFactor p hp v, ha]
    change (p.2 ^ 0) * T (p.1, p.2 ^ 3) v.1 + p.2 ^ 2 * N (p.1, p.2 ^ 3) * v.2 =
      T (p.1, p.2 ^ 3) v.1 + ((3 : ℂ)⁻¹ * N (p.1, p.2 ^ 3)) * (3 * p.2 ^ 2 * v.2)
    ring
  · intro ha hz
    rw [hFactor p hp v]
    fin_cases a
    · exact False.elim (ha rfl)
    all_goals
      simp only [cubicNormalWeight, Fin.isValue]
      norm_num
      field_simp [hz]
      <;> ring

end

end Uniruledness.AbelianCover
