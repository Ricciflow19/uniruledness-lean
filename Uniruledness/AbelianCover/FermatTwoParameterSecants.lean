import Uniruledness.AbelianCover.DiagonalCubicSecantParameters

/-!
# Two affine parameters and their inverse on the secant chart
-/

namespace Uniruledness.AbelianCover

/-- The third intersection parametrized by the unit-coordinate charts of the two skew lines. -/
def fermatAffineSecant {K : Type*} [CommRing K] (ξ a b : K) : Fin 4 → K :=
  cubicSecantThird (fermatFirstLine 1 a) (fermatSecondLine ξ 1 b)

variable {K : Type*} [Field K] [CharZero K]

/-- The coefficients of the two lines in the affine secant formula. -/
theorem fermatAffineSecant_decomposition {ξ : K} (hξ : ξ ≠ 1) (a b : K) :
    let p := fermatFirstLine (1 : K) a
    let q := fermatSecondLine ξ (1 : K) b
    let l := cubicSecantLeft p q
    let r := cubicSecantRight p q
    fermatSecantDecomposition ξ (fermatAffineSecant ξ a b) = (r, r * a, -l, -l * b) := by
  let p := fermatFirstLine (1 : K) a
  let q := fermatSecondLine ξ (1 : K) b
  let l := cubicSecantLeft p q
  let r := cubicSecantRight p q
  let w : Fin 4 → K := fun i => r * p i + (-l) * q i
  have hn : 1 - ξ ≠ 0 := sub_ne_zero.mpr (Ne.symm hξ)
  have hc : (w 0 + w 1) / (1 - ξ) = -l := by
    change (r * 1 + (-l) * 1 + (r * (-1) + (-l) * (-ξ * 1))) / (1 - ξ) = -l
    field_simp [hn] <;> ring
  have hd : (w 2 + w 3) / (1 - ξ) = -l * b := by
    change (r * a + (-l) * b + (r * (-a) + (-l) * (-ξ * b))) / (1 - ξ) = -l * b
    field_simp [hn] <;> ring
  change (w 0 - (w 0 + w 1) / (1 - ξ), w 2 - (w 2 + w 3) / (1 - ξ),
    (w 0 + w 1) / (1 - ξ), (w 2 + w 3) / (1 - ξ)) = (r, r * a, -l, -l * b)
  rw [hc, hd]
  change (r * 1 + (-l) * 1 - (-l), r * a + (-l) * b - (-l * b), -l, -l * b) = _
  congr 1 <;> ring

/-- The two parameters can be read back from the normalized secant
on the open set where neither endpoint coefficient vanishes. -/
theorem fermatAffineSecant_inverse {ξ : K} (hξ : ξ ≠ 1) (a b : K)
    (hr : cubicSecantRight (fermatFirstLine 1 a) (fermatSecondLine ξ 1 b) ≠ 0)
    (hl : cubicSecantLeft (fermatFirstLine 1 a) (fermatSecondLine ξ 1 b) ≠ 0) :
    let w := fermatSecantDecomposition ξ (fermatAffineSecant ξ a b)
    w.2.1 / w.1 = a ∧ w.2.2.2 / w.2.2.1 = b := by
  rw [fermatAffineSecant_decomposition hξ a b]
  exact ⟨(div_eq_iff hr).mpr (mul_comm _ _), (div_eq_iff (neg_ne_zero.mpr hl)).mpr (mul_comm _ _)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every point in the secant chart with both first line coordinates
nonzero is recovered up to nonzero scaling from the two affine parameters. -/
theorem fermatCubic_recovered_by_affineSecant {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (w : Fin 4 → K) (hw : fermatCubic w = 0) :
    let t := fermatSecantDecomposition ξ w
    let p := fermatFirstLine t.1 t.2.1
    let q := fermatSecondLine ξ t.2.2.1 t.2.2.2
    t.1 ≠ 0 → t.2.2.1 ≠ 0 → cubicSecantRight p q ≠ 0 →
      ∃ s : Kˣ, fermatAffineSecant ξ (t.2.1 / t.1) (t.2.2.2 / t.2.2.1) = (s : K) • w := by
  let t := fermatSecantDecomposition ξ w
  let p := fermatFirstLine t.1 t.2.1
  let q := fermatSecondLine ξ t.2.2.1 t.2.2.2
  change t.1 ≠ 0 → t.2.2.1 ≠ 0 → cubicSecantRight p q ≠ 0 → _
  intro hp hq hr
  let a := t.2.1 / t.1
  let b := t.2.2.2 / t.2.2.1
  have ha : t.1 * a = t.2.1 := (mul_comm _ _).trans (div_mul_cancel₀ _ hp)
  have hb : t.2.2.1 * b = t.2.2.2 := (mul_comm _ _).trans (div_mul_cancel₀ _ hq)
  have hP : p = t.1 • fermatFirstLine 1 a := by
    funext i
    fin_cases i <;> simp [p, fermatFirstLine, ha]
  have hQ : q = t.2.2.1 • fermatSecondLine ξ 1 b := by
    funext i
    fin_cases i <;> simp [q, fermatSecondLine, hb, mul_left_comm] <;> ring
  let d := t.1 ^ 2 * t.2.2.1 ^ 2
  have hd : d ≠ 0 := mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hq)
  let s := Units.mk0 (cubicSecantRight p q / d) (div_ne_zero hr hd)
  have hSec := fermatCubic_recovered_by_secants hξ w hw hr
  have hHom : cubicSecantThird p q = d • fermatAffineSecant ξ a b := by
    rw [hP, hQ, cubicSecantThird_scale] <;> rfl
  refine ⟨s, ?_⟩
  funext i
  change fermatAffineSecant ξ a b i = (cubicSecantRight p q / d) * w i
  apply mul_left_cancel₀ hd
  have h := congrFun hHom i
  change cubicSecantThird p q i = d * fermatAffineSecant ξ a b i at h
  rw [← h, hSec i, ← mul_assoc, mul_comm d, div_mul_cancel₀ _ hd]

end Uniruledness.AbelianCover
