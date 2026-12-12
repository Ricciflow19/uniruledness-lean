import Uniruledness.AbelianCover.FermatTwoParameterSecants

/-!
# Nonempty domain for the secant lift to the first normalization chart
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

/-- Apply a diagonal change of coordinates to the Fermat secant formulas. -/
def branchScrollAffineSecant (r : Fin 4 → K) (ξ a b : K) : Fin 4 → K :=
  fun i => fermatAffineSecant ξ a b i / r i

private theorem branchScrollAffineSecant_at_zero (r : Fin 4 → K) (ξ a : K) :
    let u := 1 - ξ ^ 2
    let v := 1 - ξ
    branchScrollAffineSecant r ξ a 0 =
      ![(u - v) / r 0, (-u + ξ * v) / r 1, (u * a) / r 2, -(u * a) / r 3] := by
  let p := fermatFirstLine (1 : K) a
  let q := fermatSecondLine ξ (1 : K) 0
  have hR : cubicSecantRight p q = 1 - ξ ^ 2 := by
    simp only [cubicSecantRight, Fin.sum_univ_four]
    change 1 * (1 : K) ^ 2 + (-1) * (-ξ * 1) ^ 2 + a * 0 ^ 2 + (-a) * (-ξ * 0) ^ 2 = _
    ring
  have hL : cubicSecantLeft p q = 1 - ξ := by
    simp only [cubicSecantLeft, Fin.sum_univ_four]
    change (1 : K) ^ 2 * 1 + (-1) ^ 2 * (-ξ * 1) + a ^ 2 * 0 + (-a) ^ 2 * (-ξ * 0) = _
    ring
  funext i
  change (cubicSecantRight p q * p i + -cubicSecantLeft p q * q i) / r i = _
  rw [hR, hL]
  fin_cases i <;> simp [p, q, fermatFirstLine, fermatSecondLine, sub_eq_add_neg] <;> ring

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- When the scroll parameter is nonzero, at least one of the two
secants with second parameter zero and first parameter one or two
has both denominators required by the first normalization chart. -/
theorem branchScrollAffineSecant_admissible {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (t : K) (ht : t ≠ 0) (r : Fin 4 → K) (hr : ∀ i, r i ≠ 0)
    (hD : branchScrollMinor (branchScrollForward t) 0 1 2 ≠ 0) :
    ∃ a : K, (a = 1 ∨ a = 2) ∧ branchScrollAffineSecant r ξ a 0 3 ≠ 0 ∧
      branchScrollRecoverX (branchScrollForward t) (fun i => branchScrollAffineSecant r ξ a 0 i ^ 3) ≠ 0 := by
  let w (a : K) := branchScrollAffineSecant r ξ a 0
  let v (a : K) (i : Fin 4) := w a i ^ 3
  let s := branchScrollForward t
  let D := branchScrollMinor s 0 1 2
  let X (a : K) := branchScrollRecoverX s (v a)
  let u := 1 - ξ ^ 2
  have hu : u ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    exact (by decide : ¬ (3 : ℕ) ∣ 2) (hξ.dvd_of_pow_eq_one 2 h.symm)
  have h₃ (a : K) (ha : a ≠ 0) : w a 3 ≠ 0 := by
    change branchScrollAffineSecant r ξ a 0 3 ≠ 0
    rw [branchScrollAffineSecant_at_zero]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hu ha)) (hr 3)
  have hRec (a : K) : D * X a = (v a 1 - v a 0) * (t + 1) - (v a 2 - v a 0) * t := by
    change D * (((v a 1 - v a 0) * ((s 2).2 - (s 0).2) -
      (v a 2 - v a 0) * ((s 1).2 - (s 0).2)) / D) = _
    rw [mul_comm D, div_mul_cancel₀ _ hD]
    simp [s, branchScrollForward]
  by_cases ha : X 1 = 0
  · have hb : X 2 ≠ 0 := by
      intro h₂
      have h0 : v 2 0 = v 1 0 := by simp [v, w, branchScrollAffineSecant_at_zero]
      have h1 : v 2 1 = v 1 1 := by simp [v, w, branchScrollAffineSecant_at_zero]
      have h2 : v 2 2 - v 1 2 = 7 * (u / r 2) ^ 3 := by
        simp only [v, w, branchScrollAffineSecant_at_zero]
        change ((u * 2) / r 2) ^ 3 - ((u * 1) / r 2) ^ 3 = _
        simp only [div_eq_mul_inv]
        ring
      have H₁ := hRec 1
      have H₂ := hRec 2
      rw [ha, mul_zero] at H₁
      rw [h₂, mul_zero, h0, h1] at H₂
      have hz : (7 * (u / r 2) ^ 3) * t = 0 := by
        linear_combination H₂ - H₁ - t * h2
      exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (div_ne_zero hu (hr 2)))) ht) hz
    exact ⟨2, Or.inr rfl, h₃ 2 (by norm_num), hb⟩
  · exact ⟨1, Or.inl rfl, h₃ 1 one_ne_zero, ha⟩

end Uniruledness.AbelianCover
