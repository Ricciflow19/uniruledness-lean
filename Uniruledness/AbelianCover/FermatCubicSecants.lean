import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Secant coordinates on the Fermat cubic surface
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

section Ring

variable {K : Type*} [CommRing K]

def fermatCubic (x : Fin 4 → K) : K := ∑ i, x i ^ 3

def fermatFirstLine (a b : K) : Fin 4 → K := ![a, -a, b, -b]

def fermatSecondLine (ξ c d : K) : Fin 4 → K := ![c, -ξ * c, d, -ξ * d]

theorem fermatFirstLine_on_cubic (a b : K) : fermatCubic (fermatFirstLine a b) = 0 := by
  simp only [fermatCubic, Fin.sum_univ_four]
  change a ^ 3 + (-a) ^ 3 + b ^ 3 + (-b) ^ 3 = 0
  ring

theorem fermatSecondLine_on_cubic {ξ : K} (hξ : ξ ^ 3 = 1) (c d : K) :
    fermatCubic (fermatSecondLine ξ c d) = 0 := by
  have h : (-ξ) ^ 3 = -1 := by linear_combination -hξ
  simp only [fermatCubic, Fin.sum_univ_four]
  change c ^ 3 + (-ξ * c) ^ 3 + d ^ 3 + (-ξ * d) ^ 3 = 0
  simp only [mul_pow, h, neg_one_mul]
  ring

def cubicSecantLeft (p q : Fin 4 → K) : K := ∑ i, p i ^ 2 * q i

def cubicSecantRight (p q : Fin 4 → K) : K := ∑ i, p i * q i ^ 2

/-- Coordinates of the third cubic intersection of the secant through two cubic points. -/
def cubicSecantThird (p q : Fin 4 → K) : Fin 4 → K :=
  fun i => cubicSecantRight p q * p i + (-cubicSecantLeft p q) * q i

private theorem fermatCubic_on_line (p q : Fin 4 → K) (a b : K) :
    fermatCubic (fun i => a * p i + b * q i) =
      a ^ 3 * fermatCubic p + b ^ 3 * fermatCubic q +
        3 * a * b * (a * cubicSecantLeft p q + b * cubicSecantRight p q) := by
  simp only [fermatCubic, cubicSecantLeft, cubicSecantRight, Fin.sum_univ_four]
  ring

theorem cubicSecantThird_on_cubic (p q : Fin 4 → K)
    (hp : fermatCubic p = 0) (hq : fermatCubic q = 0) :
    fermatCubic (cubicSecantThird p q) = 0 := by
  change fermatCubic (fun i => cubicSecantRight p q * p i + (-cubicSecantLeft p q) * q i) = 0
  rw [fermatCubic_on_line, hp, hq]
  ring

end Ring

variable {K : Type*} [Field K] [CharZero K]

/-- The two skew lines give complementary two-dimensional vector subspaces. -/
def fermatSecantDecomposition (ξ : K) (w : Fin 4 → K) : K × K × K × K :=
  let c := (w 0 + w 1) / (1 - ξ)
  let d := (w 2 + w 3) / (1 - ξ)
  (w 0 - c, w 2 - d, c, d)

theorem fermatSecantDecomposition_add {ξ : K} (hξ : ξ ≠ 1) (w : Fin 4 → K) :
    let t := fermatSecantDecomposition ξ w
    fermatFirstLine t.1 t.2.1 + fermatSecondLine ξ t.2.2.1 t.2.2.2 = w := by
  have h : 1 - ξ ≠ 0 := sub_ne_zero.mpr (Ne.symm hξ)
  funext i
  fin_cases i <;>
    simp [fermatSecantDecomposition, fermatFirstLine, fermatSecondLine] <;>
    field_simp [h] <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- Off the vanishing set of the right secant coefficient, every
Fermat point is recovered projectively by the secant parametrization. -/
theorem fermatCubic_recovered_by_secants {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (w : Fin 4 → K) (hw : fermatCubic w = 0) :
    let t := fermatSecantDecomposition ξ w
    let p := fermatFirstLine t.1 t.2.1
    let q := fermatSecondLine ξ t.2.2.1 t.2.2.2
    cubicSecantRight p q ≠ 0 →
      ∀ i, cubicSecantThird p q i = cubicSecantRight p q * w i := by
  let t := fermatSecantDecomposition ξ w
  let p := fermatFirstLine t.1 t.2.1
  let q := fermatSecondLine ξ t.2.2.1 t.2.2.2
  have hne : ξ ≠ 1 := by
    intro h
    exact (by decide : ¬ (3 : ℕ) ∣ 1) (hξ.dvd_of_pow_eq_one 1 (by simpa only [pow_one] using h))
  have hp : fermatCubic p = 0 := fermatFirstLine_on_cubic _ _
  have hq : fermatCubic q = 0 := fermatSecondLine_on_cubic hξ.pow_eq_one _ _
  have hsum : p + q = w := fermatSecantDecomposition_add hne w
  have h := fermatCubic_on_line p q 1 1
  simp only [one_pow, one_mul, mul_one, hp, hq, zero_add] at h
  have h₀ : fermatCubic (p + q) = 0 := by rw [hsum]; exact hw
  have hCoeff : cubicSecantLeft p q + cubicSecantRight p q = 0 := by
    have hm : (3 : K) * (cubicSecantLeft p q + cubicSecantRight p q) = 0 := h.symm.trans h₀
    exact (mul_eq_zero.mp hm).resolve_left (by norm_num)
  change cubicSecantRight p q ≠ 0 → ∀ i : Fin 4, cubicSecantThird p q i = cubicSecantRight p q * w i
  intro _ i
  rw [← hsum]
  change cubicSecantRight p q * p i + (-cubicSecantLeft p q) * q i =
    cubicSecantRight p q * (p i + q i)
  linear_combination -q i * hCoeff

end Uniruledness.AbelianCover
