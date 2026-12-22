import Uniruledness.AbelianCover.BranchScrollDiagonalCubic

/-!
# Homogeneity and open-set recovery of the diagonal cubic parametrization
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

/-- The third secant intersection is bihomogeneous of degree
two in each of the two line parameters. -/
theorem cubicSecantThird_scale (p q : Fin 4 → K) (a b : K) :
    cubicSecantThird (a • p) (b • q) = (a ^ 2 * b ^ 2) • cubicSecantThird p q := by
  funext i
  simp only [cubicSecantThird, cubicSecantLeft, cubicSecantRight,
    Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
  ring

private theorem primitiveCubicSquare_ne_one {ξ : K} (hξ : IsPrimitiveRoot ξ 3) : ξ ^ 2 ≠ 1 := by
  intro h
  exact (by decide : ¬ (3 : ℕ) ∣ 2) (hξ.dvd_of_pow_eq_one 2 h)

/-- The open domain of the secant formula where the third intersection
has nonzero fourth coordinate contains an explicit pair of points. -/
theorem fermatCubic_secant_nonzero_fourth {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    ∃ a b c d : K,
      cubicSecantRight (fermatFirstLine a b) (fermatSecondLine ξ c d) ≠ 0 ∧
        cubicSecantThird (fermatFirstLine a b) (fermatSecondLine ξ c d) 3 ≠ 0 := by
  let p := fermatFirstLine (1 : K) 1
  let q := fermatSecondLine ξ 1 0
  have hB : cubicSecantRight p q = 1 - ξ ^ 2 := by
    simp only [cubicSecantRight, Fin.sum_univ_four]
    change 1 * (1 : K) ^ 2 + (-1) * (-ξ * 1) ^ 2 + 1 * 0 ^ 2 + (-1) * (-ξ * 0) ^ 2 = _
    ring
  have hb : cubicSecantRight p q ≠ 0 :=
    hB.symm ▸ sub_ne_zero.mpr (Ne.symm (primitiveCubicSquare_ne_one hξ))
  refine ⟨1, 1, 1, 0, hb, ?_⟩
  have h : cubicSecantThird p q 3 = -cubicSecantRight p q := by
    change cubicSecantRight p q * (-1) + (-cubicSecantLeft p q) * (-ξ * 0) = _
    ring
  change cubicSecantThird p q 3 ≠ 0
  rw [h]
  exact neg_ne_zero.mpr hb

set_option backward.isDefEq.respectTransparency false in
/-- After adjoining nonzero cube roots of the diagonal coefficients,
the rescaled secant formulas recover every point whose right secant
coefficient is nonzero. -/
theorem diagonalCubic_recovered_by_secants (c r w : Fin 4 → K) {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (hr : ∀ i, r i ^ 3 = c i) (hr₀ : ∀ i, r i ≠ 0)
    (hw : ∑ i, c i * w i ^ 3 = 0) :
    let W : Fin 4 → K := fun i => r i * w i
    let t := fermatSecantDecomposition ξ W
    let p := fermatFirstLine t.1 t.2.1
    let q := fermatSecondLine ξ t.2.2.1 t.2.2.2
    cubicSecantRight p q ≠ 0 →
      ∀ i : Fin 4, cubicSecantThird p q i / r i = cubicSecantRight p q * w i := by
  let W : Fin 4 → K := fun i => r i * w i
  let t := fermatSecantDecomposition ξ W
  let p := fermatFirstLine t.1 t.2.1
  let q := fermatSecondLine ξ t.2.2.1 t.2.2.2
  have hW : fermatCubic W = 0 := by simpa only [fermatCubic, W, mul_pow, hr] using hw
  change cubicSecantRight p q ≠ 0 →
    ∀ i : Fin 4, cubicSecantThird p q i / r i = cubicSecantRight p q * w i
  intro h i
  have hEq : cubicSecantThird p q i = cubicSecantRight p q * (r i * w i) :=
    fermatCubic_recovered_by_secants hξ W hW h i
  exact (div_eq_iff (hr₀ i)).mpr (hEq.trans (by ring))

end Uniruledness.AbelianCover
