import Mathlib.MeasureTheory.Integral.CircleIntegral
import Uniruledness.AbelianCover.WallCotangentChernDegree

/-!
# Analytic circle integrals of wall transition differentials
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential LaurentPolynomial Metric
open Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

/-- Evaluate the finite Laurent expansion as a complex function. -/
def complexLaurentValue (p : LaurentPolynomial ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ p.coeff.support, p.coeff n * z ^ n

theorem complexLaurentValue_monomial (a : ℂ) (n : ℤ) (z : ℂ) :
    complexLaurentValue (LaurentPolynomial.C a * LaurentPolynomial.T n) z = a * z ^ n := by
  by_cases ha : a = 0
  · simp [ha, complexLaurentValue]
  · rw [complexLaurentValue, support_coeff_C_mul_T_of_ne_zero ha, Finset.sum_singleton,
      ← single_eq_C_mul_T]
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

private theorem integral_zpow_negOne {r : ℝ} (hr : 0 < r) :
    (∮ z in C((0 : ℂ), r), z ^ (-1 : ℤ)) = 2 * (Real.pi : ℂ) * Complex.I := by
  have h : (0 : ℂ) ∈ ball 0 r := by simpa only [mem_ball, dist_self] using hr
  simpa only [sub_zero, zpow_neg_one] using circleIntegral.integral_sub_inv_of_mem_ball h

private theorem circleIntegrable_zpow (n : ℤ) {r : ℝ} (hr : 0 < r) :
    CircleIntegrable (fun z : ℂ => z ^ n) 0 r := by
  have h : (0 : ℂ) ∉ sphere 0 |r| := by simpa only [mem_sphere, dist_self, abs_of_pos hr] using hr.ne
  simpa only [sub_zero] using
    (circleIntegrable_sub_zpow_iff (c := 0) (w := 0) (R := r) (n := n)).mpr (Or.inr (Or.inr h))

/-- On a positively oriented circle about the origin, the integral of
a Laurent coefficient function is (2πi) times its coefficient at (-1). -/
theorem integral_complexLaurentValue (p : LaurentPolynomial ℂ) {r : ℝ} (hr : 0 < r) :
    (∮ z in C((0 : ℂ), r), complexLaurentValue p z) =
      2 * (Real.pi : ℂ) * Complex.I * p.coeff (-1) := by
  unfold complexLaurentValue
  rw [circleIntegral.integral_fun_sum (fun n _ => by
    simpa only [Pi.smul_apply, smul_eq_mul] using
      (circleIntegrable_zpow n hr).const_fun_smul (a := p.coeff n))]
  have hTerm (n : ℤ) :
      (∮ z in C((0 : ℂ), r), p.coeff n * z ^ n) =
        if n = -1 then p.coeff n * (2 * (Real.pi : ℂ) * Complex.I) else 0 := by
    rw [circleIntegral.integral_const_mul]
    split_ifs with h
    · subst n
      rw [integral_zpow_negOne hr]
    · have h0 : (∮ z in C((0 : ℂ), r), z ^ n) = 0 := by
        simpa only [sub_zero] using circleIntegral.integral_sub_zpow_of_ne h 0 0 r
      rw [h0, mul_zero]
  simp_rw [hTerm]
  rw [Finset.sum_eq_single (-1)]
  · rw [if_pos rfl, mul_comm]
  · intro n _ hn
    rw [if_neg hn]
  · intro hn
    rw [if_pos rfl, Finsupp.notMem_support_iff.mp hn, zero_mul]

/-- Integrating the coefficient of the actual algebraic differential
over the standard overlap gives the same trace as the algebraic residue. -/
theorem integral_wallLaurentCotangent_trace
    (ω : Ω[LaurentPolynomial ℂ⁄ℂ]) {r : ℝ} (hr : 0 < r) :
    (∮ z in C((0 : ℂ), r), complexLaurentValue (wallLaurentCotangentCoefficient ℂ ω) z) =
      2 * (Real.pi : ℂ) * Complex.I * wallLaurentCotangentTrace ℂ ω :=
  integral_complexLaurentValue _ hr

set_option maxHeartbeats 4400000 in
/-- The complex logarithmic derivative of a Laurent unit integrates to
its algebraic order times (2πi). -/
theorem integral_laurentUnit_logDerivative (u : (LaurentPolynomial ℂ)ˣ) {r : ℝ} (hr : 0 < r) :
    (∮ z in C((0 : ℂ), r), deriv (complexLaurentValue u) z / complexLaurentValue u z) =
      2 * (Real.pi : ℂ) * Complex.I * (orderAtChartOrigin ℂ (u : LaurentPolynomial ℂ) : ℂ) := by
  obtain ⟨a, n, ha, hMonomial⟩ := laurentUnit_monomial ℂ u
  rw [hMonomial, orderAtChartOrigin_C_mul_T ℂ a ha]
  have he : complexLaurentValue (LaurentPolynomial.C a * LaurentPolynomial.T n) = fun z => a * z ^ n :=
    funext (complexLaurentValue_monomial a n)
  rw [he]
  have hC := circleIntegral.integral_congr (c := 0) (R := r) (E := ℂ) hr.le
    (f := fun z => deriv (fun w : ℂ => a * w ^ n) z / (a * z ^ n))
    (g := fun z => (n : ℂ) * z ^ (-1 : ℤ)) (fun z hz => by
      have h0 : z ≠ 0 := by
        rintro rfl
        have h := Metric.mem_sphere.mp hz
        exact hr.ne' (by simpa only [dist_self] using h.symm)
      change deriv (fun w : ℂ => a * w ^ n) z / (a * z ^ n) = (n : ℂ) * z ^ (-1 : ℤ)
      rw [((hasDerivAt_zpow n z (Or.inl h0)).const_mul a).deriv, zpow_sub₀ h0, zpow_one, zpow_neg_one]
      field_simp [ha, h0, zpow_ne_zero n h0] <;> ring)
  rw [hC, circleIntegral.integral_const_mul, integral_zpow_negOne hr, mul_comm]

/-- The logarithmic derivative of the actual transition of a wall line
integrates to its geometric degree times (2πi). -/
theorem integral_wallLineBundle_transition_degree {w : WallIndex} {M : (wallCurve ℂ w).Modules}
    (E : WallAffineFrames ℂ M) {r : ℝ} (hr : 0 < r) :
    let u := specStructureModuleIsoUnit ((wallFrameOnLaurent ℂ 1 (E 1)).symm ≪≫ wallFrameOnLaurent ℂ 0 (E 0))
    (∮ z in C((0 : ℂ), r), deriv (complexLaurentValue u) z / complexLaurentValue u z) =
      2 * (Real.pi : ℂ) * Complex.I * (wallLineBundleDegree ℂ E : ℂ) :=
  integral_laurentUnit_logDerivative _ hr

end

end Uniruledness.AbelianCover
