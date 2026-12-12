import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv

/-!
# A positive Hermitian density for a Laurent monomial transition
-/

namespace Uniruledness.AbelianCover

open Complex
open scoped ContDiff

noncomputable section

/-- The positive density on an affine line obtained by taking an
integer power of one plus the squared norm of the coordinate. -/
def radialHermitianDensity (m : ℤ) (z : ℂ) : ℝ := (1 + Complex.normSq z) ^ m

private theorem radialHermitianDensity_base_pos (z : ℂ) : 0 < 1 + Complex.normSq z :=
  add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg z)

/-- The radial Hermitian line density is positive everywhere. -/
theorem radialHermitianDensity_pos (m : ℤ) (z : ℂ) : 0 < radialHermitianDensity m z :=
  zpow_pos (radialHermitianDensity_base_pos z) m

/-- All integer powers of the positive radial density are smooth. -/
theorem radialHermitianDensity_contDiff (m : ℤ) (r : ℕ∞ω) : ContDiff ℝ r (radialHermitianDensity m) := by
  have hSq : ContDiff ℝ r Complex.normSq := by
    change ContDiff ℝ r (fun z : ℂ => z.re * z.re + z.im * z.im)
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hBase : ContDiff ℝ r (fun z : ℂ => 1 + Complex.normSq z) := contDiff_const.add hSq
  cases m with
  | ofNat n =>
    change ContDiff ℝ r (fun z : ℂ => (1 + Complex.normSq z) ^ (n : ℤ))
    simpa only [zpow_natCast] using hBase.pow n
  | negSucc n =>
    change ContDiff ℝ r (fun z : ℂ => ((1 + Complex.normSq z) ^ (n + 1))⁻¹)
    exact (hBase.pow (n + 1)).inv (fun z => pow_ne_zero _ (radialHermitianDensity_base_pos z).ne')

/-- The two radial densities match under inversion and the squared norm
of a Laurent monomial frame transition. -/
theorem radialHermitianDensity_inv_mul_normSq_monomial (a z : ℂ) (m : ℤ) (hz : z ≠ 0) :
    Complex.normSq a * radialHermitianDensity (-m) z⁻¹ =
      radialHermitianDensity (-m) z * Complex.normSq (a * z ^ m) := by
  have h : Complex.normSq z ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hBase : 1 + (Complex.normSq z)⁻¹ = (1 + Complex.normSq z) / Complex.normSq z := by
    field_simp [h]
    ring
  simp only [radialHermitianDensity, map_inv₀, map_mul, map_zpow₀]
  rw [hBase, div_zpow, zpow_neg (Complex.normSq z), div_inv_eq_mul]
  ring

end

end Uniruledness.AbelianCover
