import Uniruledness.AbelianCover.CanonicalIntersectionFromPairings

/-!
# Recovering exceptional intersection coefficients from the deck action
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The deck action and the sum of the exceptional sheets determine
the mixed and diagonal coefficients from intersections of pullbacks.
Distinct sheets are disjoint, so they contribute no cross terms. -/
theorem canonicalPairing_exceptional_coefficients_from_trace
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V) (A : CoverCharacter → V) (x : ℝ)
    (hMixInv : ∀ i g, B b (A (g + i)) = B b (A i))
    (hDiagInv : ∀ i g, B (A (g + i)) (A (g + i)) = B (A i) (A i))
    (hOff : ∀ i j, i ≠ j → B (A i) (A j) = 0)
    (hMixSum : B b (∑ i, A i) = -27 * x)
    (hDiagSum : B (∑ i, A i) (∑ i, A i) = 54) :
    (∀ i, B b (A i) = -x) ∧
    (∀ i j, B (A i) (A j) = if i = j then 2 else 0) := by
  classical
  have hMix (i : CoverCharacter) : B b (A i) = B b (A 0) := by
    simpa only [add_zero] using hMixInv 0 i
  have hDiag (i : CoverCharacter) : B (A i) (A i) = B (A 0) (A 0) := by
    simpa only [add_zero] using hDiagInv 0 i
  have hMix0 : B b (A 0) = -x := by
    simp only [map_sum, hMix, Finset.sum_const, Finset.card_univ, coverCharacter_card] at hMixSum
    norm_num [nsmul_eq_mul] at hMixSum
    linarith
  have hDiag0 : B (A 0) (A 0) = 2 := by
    have hRow (i : CoverCharacter) : B (A i) (∑ j, A j) = B (A i) (A i) := by
      rw [map_sum, Finset.sum_eq_single i]
      · intro j _ hji
        exact hOff i j (Ne.symm hji)
      · simp
    have hTotal : B (∑ i, A i) (∑ i, A i) = ∑ i, B (A i) (∑ j, A j) := by
      rw [show B (∑ i, A i) = ∑ i, B (A i) from map_sum B _ _, LinearMap.sum_apply]
    simp only [hTotal, hRow, hDiag, Finset.sum_const, Finset.card_univ, coverCharacter_card] at hDiagSum
    norm_num [nsmul_eq_mul] at hDiagSum
    linarith
  refine ⟨fun i => (hMix i).trans hMix0, ?_⟩
  intro i j
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, hDiag i, hDiag0]
  · rw [if_neg h, hOff i j h]

/-- Positivity on the indicated cone follows from the three pullback
intersection values and deck-invariant disjoint exceptional sheets. -/
theorem canonicalPairing_pos_of_deckTrace
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V) (A : CoverCharacter → V)
    (x y z : ℝ) (u : CoverCharacter → ℝ)
    (hBase : B b b = 27 * ((2 / 3 : ℝ) * (x ^ 2 + x * y + x * z + y ^ 2 + 2 * y * z)))
    (hSymm : ∀ v w, B v w = B w v)
    (hMixInv : ∀ i g, B b (A (g + i)) = B b (A i))
    (hDiagInv : ∀ i g, B (A (g + i)) (A (g + i)) = B (A i) (A i))
    (hOff : ∀ i j, i ≠ j → B (A i) (A j) = 0)
    (hMixSum : B b (∑ i, A i) = -27 * x)
    (hDiagSum : B (∑ i, A i) (∑ i, A i) = 54)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : (∑ i, u i) = 0) :
    0 < B (b + ∑ i, u i • A i) (b + ∑ i, u i • A i) := by
  obtain ⟨hMix, hEx⟩ :=
    canonicalPairing_exceptional_coefficients_from_trace B b A x hMixInv hDiagInv hOff hMixSum hDiagSum
  exact canonicalPairing_pos_of_coordinate_values B b A x y z u hBase hMix hSymm hEx hx hy hz hu

end

end Uniruledness.AbelianCover
