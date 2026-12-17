import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Pair symmetry from the first Bianchi identity
-/

namespace Uniruledness.AbelianCover

/-- A real curvature tensor that is alternating in each pair of
arguments and satisfies the first Bianchi identity is symmetric
under interchange of the two pairs. -/
theorem curvaturePairSymmetry_of_bianchi {V : Type*} (T : V → V → V → V → ℝ)
    (hFirst : ∀ a b c d, T a b c d = -T b a c d)
    (hLast : ∀ a b c d, T a b c d = -T a b d c)
    (hBianchi : ∀ a b c d, T a b c d + T b c a d + T c a b d = 0)
    (a b c d : V) : T a b c d = T c d a b := by
  have h₁ := hBianchi a b c d
  have h₂ := hBianchi a b d c
  have h₃ := hBianchi a c d b
  have h₄ := hBianchi b c d a
  rw [hFirst c a b d] at h₁
  rw [hLast a b d c, hFirst d a b c] at h₂
  rw [hLast a c d b, hFirst d a c b, hLast a d c b, neg_neg] at h₃
  rw [hLast b c d a, hLast c d b a, hFirst d b c a, hLast b d c a, neg_neg] at h₄
  linarith only [h₁, h₂, h₃, h₄]

end Uniruledness.AbelianCover
