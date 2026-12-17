import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The three arcs lifting one turn of a transverse cubic meridian
-/

namespace Uniruledness.AbelianCover

open unitInterval

noncomputable section

/-- The `j`-th third of a positive circle centered at the origin,
starting from the positive imaginary ray. -/
def transverseCubicDiskArc (r : ℝ) (j : ℕ) (t : I) : ℂ :=
  (r : ℂ) * Complex.I *
    Complex.exp (((2 * Real.pi * ((j : ℝ) + (t : ℝ)) / 3 : ℝ) : ℂ) * Complex.I)

/-- The positive circle downstairs starts on the negative imaginary ray. -/
def transverseCubicDiskCircle (r : ℝ) (t : I) : ℂ :=
  -((r : ℂ) * Complex.I) * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)

theorem transverseCubicDiskArc_continuous (r : ℝ) (j : ℕ) : Continuous (transverseCubicDiskArc r j) := by
  unfold transverseCubicDiskArc
  fun_prop

theorem transverseCubicDiskCircle_continuous (r : ℝ) : Continuous (transverseCubicDiskCircle r) := by
  unfold transverseCubicDiskCircle
  fun_prop

theorem transverseCubicDiskArc_norm (r : ℝ) (hr : 0 ≤ r) (j : ℕ) (t : I) :
    ‖transverseCubicDiskArc r j t‖ = r := by
  rw [transverseCubicDiskArc, norm_mul, norm_mul, Complex.norm_of_nonneg hr, Complex.norm_I, Complex.norm_exp]
  simp [Complex.mul_re]

theorem transverseCubicDiskCircle_norm (r : ℝ) (hr : 0 ≤ r) (t : I) :
    ‖transverseCubicDiskCircle r t‖ = r := by
  rw [transverseCubicDiskCircle, norm_mul, norm_neg, norm_mul, Complex.norm_of_nonneg hr,
    Complex.norm_I, Complex.norm_exp]
  simp [Complex.mul_re]

theorem transverseCubicDiskArc_end (r : ℝ) (j : ℕ) :
    transverseCubicDiskArc r j 1 = transverseCubicDiskArc r (j + 1) 0 := by
  have h : (j : ℝ) + ((1 : I) : ℝ) = ((j + 1 : ℕ) : ℝ) + ((0 : I) : ℝ) := by simp
  simp only [transverseCubicDiskArc, h]

theorem transverseCubicDiskArc_three (r : ℝ) :
    transverseCubicDiskArc r 3 0 = transverseCubicDiskArc r 0 0 := by
  have h : (((2 * Real.pi * ((3 : ℕ) + ((0 : I) : ℝ)) / 3 : ℝ) : ℂ)) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I := by
    simp <;> ring
  unfold transverseCubicDiskArc
  rw [h, Complex.exp_two_pi_mul_I]
  simp

theorem transverseCubicDiskCircle_end (r : ℝ) :
    transverseCubicDiskCircle r 1 = transverseCubicDiskCircle r 0 := by
  simp [transverseCubicDiskCircle, Complex.ofReal_mul]

set_option maxHeartbeats 14000000 in
/-- Each third of the upstairs circle projects to one positive circuit
of the downstairs circle. -/
theorem transverseCubicDiskArc_cube (r : ℝ) (j : ℕ) (t : I) :
    transverseCubicDiskArc r j t ^ 3 = transverseCubicDiskCircle (r ^ 3) t := by
  have hI : Complex.I ^ 3 = -Complex.I := by
    rw [show Complex.I ^ 3 = (Complex.I * Complex.I) * Complex.I by ring, Complex.I_mul_I, neg_one_mul]
  have hExp :
      (3 : ℕ) * ((((2 * Real.pi * ((j : ℝ) + (t : ℝ)) / 3 : ℝ) : ℂ)) * Complex.I) =
        (j : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) +
          (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [transverseCubicDiskArc, mul_pow, mul_pow, hI, ← Complex.exp_nat_mul, hExp, Complex.exp_add,
    Complex.exp_nat_mul_two_pi_mul_I, one_mul, transverseCubicDiskCircle, Complex.ofReal_pow]
  ring

end

end Uniruledness.AbelianCover
