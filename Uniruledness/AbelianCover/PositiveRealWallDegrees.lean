import Uniruledness.AbelianCover.CanonicalIntersectionDeckTrace
import Uniruledness.AppendixA.WallDegrees

/-!
# Positivity of the real base coordinates from wall pairings
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

/-- Extend the degree against a toric wall class to real coefficients. -/
def realWallDegree (x y z : ℝ) (c : Ray) : ℝ :=
  (c.x : ℝ) * x + (c.y : ℝ) * y + (c.z : ℝ) * z

private theorem positiveOnInvariantWallClasses_iff (x y z : ℝ) :
    (∀ c ∈ invariantCurveClasses, 0 < realWallDegree x y z c) ↔
      0 < x ∧ 0 < y ∧ 0 < z := by
  rw [invariantCurveClasses_eq]
  constructor
  · intro h
    exact ⟨by simpa [realWallDegree] using h ⟨1, 0, 0⟩ (by decide),
      by simpa [realWallDegree] using h ⟨0, 1, 0⟩ (by decide),
      by simpa [realWallDegree] using h ⟨0, 0, 1⟩ (by decide)⟩
  · rintro ⟨hx, hy, hz⟩ c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [realWallDegree] <;> linarith

/-- The real strict wall inequalities are equivalent to positivity
of the three base coordinates. These are the degrees obtained from
the actual restrictions of the three boundary classes. -/
theorem positiveOnRealWallDegrees_iff (K : Type u) [Field K] (x y z : ℝ) :
    (∀ w : WallIndex, 0 < realWallDegree x y z (wallNumericalClass K w)) ↔
      0 < x ∧ 0 < y ∧ 0 < z := by
  rw [← positiveOnInvariantWallClasses_iff x y z, ← wallNumericalClasses_eq K]
  constructor
  · intro h c hc
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
    exact h w
  · intro h w
    exact h _ (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨w, by simp, rfl⟩))

/-- Finite wall lifts with positive degree preserve and reflect the
strict inequalities for the three real base coordinates. -/
theorem positiveOnFiniteWallDegrees_iff (K : Type u) [Field K] (x y z : ℝ) (degree : WallIndex → ℕ)
    (hDegree : ∀ w, 0 < degree w) :
    (∀ w, 0 < (degree w : ℝ) * realWallDegree x y z (wallNumericalClass K w)) ↔
      0 < x ∧ 0 < y ∧ 0 < z := by
  rw [← positiveOnRealWallDegrees_iff K x y z]
  have hd (w : WallIndex) : 0 < (degree w : ℝ) := by exact_mod_cast hDegree w
  constructor
  · intro h w
    by_contra! hw
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (hd w).le hw)) (h w)
  · intro h w
    exact mul_pos (hd w) (h w)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The projection values on finite wall lifts supply the positivity
of all base coordinates in the canonical pairing. -/
theorem canonicalPairing_pos_of_positiveFiniteWallDegrees
    (K : Type u) [Field K] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V) (A : CoverCharacter → V)
    (x y z : ℝ) (u : CoverCharacter → ℝ) (degree : WallIndex → ℕ)
    (hDegree : ∀ w, 0 < degree w)
    (hWalls : ∀ w, 0 < (degree w : ℝ) * realWallDegree x y z (wallNumericalClass K w))
    (hBase : B b b = 27 * ((2 / 3 : ℝ) * (x ^ 2 + x * y + x * z + y ^ 2 + 2 * y * z)))
    (hSymm : ∀ v w, B v w = B w v)
    (hMixInv : ∀ i g, B b (A (g + i)) = B b (A i))
    (hDiagInv : ∀ i g, B (A (g + i)) (A (g + i)) = B (A i) (A i))
    (hOff : ∀ i j, i ≠ j → B (A i) (A j) = 0)
    (hMixSum : B b (∑ i, A i) = -27 * x)
    (hDiagSum : B (∑ i, A i) (∑ i, A i) = 54)
    (hu : (∑ i, u i) = 0) :
    0 < B (b + ∑ i, u i • A i) (b + ∑ i, u i • A i) := by
  obtain ⟨hx, hy, hz⟩ := (positiveOnFiniteWallDegrees_iff K x y z degree hDegree).mp hWalls
  exact canonicalPairing_pos_of_deckTrace B b A x y z u hBase hSymm hMixInv hDiagInv
    hOff hMixSum hDiagSum hx hy hz hu

end

end Uniruledness.AbelianCover
