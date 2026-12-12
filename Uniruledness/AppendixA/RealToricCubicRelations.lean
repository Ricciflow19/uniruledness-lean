import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The real cubic from the toric nonfaces and the exceptional normalization
-/

namespace Uniruledness.AppendixA

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

set_option maxHeartbeats 5500000 in
/-- The nonface relations and the normalization A·P² = 1 determine the
real canonical cubic evaluated twice on xP + yQ + zH. -/
theorem toricCanonicalCube_square_of_real_trilinear
    (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (P Q H : E)
    (hFirst : ∀ a b c, T a b c = T b a c) (hLast : ∀ a b c, T a b c = T a c b)
    (h05P : T ((-2 : ℝ) • P + Q) H P = 0)
    (h05Q : T ((-2 : ℝ) • P + Q) H Q = 0)
    (h05H : T ((-2 : ℝ) • P + Q) H H = 0)
    (h12P : T (Q - H) P P = 0)
    (h12Q : T (Q - H) P Q = 0)
    (h12H : T (Q - H) P H = 0)
    (h234 : T P (P - Q + H) (P - Q + H) = 0)
    (h345 : T (P - Q + H) (P - Q + H) H = 0)
    (hNorm : T ((-2 : ℝ) • P + Q) P P = 1) (x y z : ℝ) :
    T ((-3 : ℝ) • P + (2 : ℝ) • H) (x • P + y • Q + z • H) (x • P + y • Q + z • H) =
      2 * (x ^ 2 + x * y + x * z + y ^ 2 + 2 * y * z) := by
  have hQPP : T Q P P = T P P Q := (hFirst Q P P).trans (hLast P Q P)
  have hHPP : T H P P = T P P H := (hFirst H P P).trans (hLast P H P)
  have hQQP : T Q Q P = T P Q Q := (hLast Q Q P).trans (hFirst Q P Q)
  have hQHP : T Q H P = T P Q H := (hLast Q H P).trans (hFirst Q P H)
  have hHPQ : T H P Q = T P Q H := (hFirst H P Q).trans (hLast P H Q)
  have hHQP : T H Q P = T P Q H := (hFirst H Q P).trans hQHP
  have hHPH : T H P H = T P H H := hFirst H P H
  have hHHP : T H H P = T P H H := (hLast H H P).trans hHPH
  have hHQQ : T H Q Q = T Q Q H := (hFirst H Q Q).trans (hLast Q H Q)
  have hHQH : T H Q H = T Q H H := hFirst H Q H
  have hHHQ : T H H Q = T Q H H := (hLast H H Q).trans hHQH
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hQPP, hHPP, hQQP, hQHP, hHPQ, hHQP, hHPH, hHHP, hHQQ, hHQH, hHHQ,
    hLast P Q P, hLast P H P, hFirst Q P Q, hFirst Q P H, hLast P H Q, hLast Q H Q]
    at h05P h05Q h05H h12P h12Q h12H h234 h345 hNorm ⊢
  have ePPP : T P P P = 0 := by linarith only [h12P, h12Q, h12H, h234]
  have ePPQ : T P P Q = 1 := by linarith only [ePPP, hNorm]
  have ePPH : T P P H = 1 := by linarith only [ePPQ, h12P]
  have ePQH : T P Q H = 2 := by linarith only [ePPH, h05P]
  have ePQQ : T P Q Q = 2 := by linarith only [ePQH, h12Q]
  have ePHH : T P H H = 2 := by linarith only [ePQH, h12H]
  have eQQH : T Q Q H = 4 := by linarith only [ePQH, h05Q]
  have eQHH : T Q H H = 4 := by linarith only [ePHH, h05H]
  simp only [ePPP, ePPQ, ePPH, ePQH, ePQQ, ePHH, eQQH, eQHH] at h345 ⊢
  have eHHH : T H H H = 3 := by linarith only [h345]
  rw [eHHH]
  ring

end Uniruledness.AppendixA
