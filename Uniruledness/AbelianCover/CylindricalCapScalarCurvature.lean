import Uniruledness.AbelianCover.ConformalScalarCurvature
import Uniruledness.AbelianCover.RadialQuadraticCalculus

/-!
# A positive conformal cap and its cylindrical limit
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The conformal factor `1 / (a + |x|²)`, giving a smooth cap
when `a > 0` and the round cylinder away from the origin when `a = 0`. -/
def cylindricalCapScale (a : ℝ) (x : I → ℝ) : ℝ := 1 / quadraticRadialDenominator a x

private def cylindricalCapCovector (a : ℝ) (x : I → ℝ) (i : I) : ℝ :=
  -x i / quadraticRadialDenominator a x

private theorem cylindricalCapCovector_eq_gradient (a : ℝ) (x : I → ℝ) (i : I)
    (hd : quadraticRadialDenominator a x ≠ 0) :
    cylindricalCapCovector a x i = coordinatePartial (cylindricalCapScale a) x i /
      (2 * cylindricalCapScale a x) := by
  have h := realHasFDerivAt_quotient (hasFDerivAt_const (1 : ℝ) x)
    (quadraticRadialDenominator_hasFDerivAt a x) hd
  unfold cylindricalCapCovector coordinatePartial cylindricalCapScale
  rw [h.fderiv]
  simp only [add_apply, smul_apply, zero_apply, smul_eq_mul, quadraticRadialDenominatorDerivative_single]
  field_simp [hd]
  ring

omit [DecidableEq I] in
private theorem cylindricalCapCovector_hasFDerivAt (a : ℝ) (x : I → ℝ) (i : I)
    (hd : quadraticRadialDenominator a x ≠ 0) :
    HasFDerivAt (fun y => cylindricalCapCovector a y i)
      ((quadraticRadialDenominator a x)⁻¹ •
          (-(ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ)) +
        (-x i * -(quadraticRadialDenominator a x ^ 2)⁻¹) • quadraticRadialDenominatorDerivative x) x :=
  realHasFDerivAt_quotient ((ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).hasFDerivAt.neg)
    (quadraticRadialDenominator_hasFDerivAt a x) hd

private theorem cylindricalCapCovector_partial_diag (a : ℝ) (x : I → ℝ) (i : I)
    (hd : quadraticRadialDenominator a x ≠ 0) :
    coordinatePartial (fun y => cylindricalCapCovector a y i) x i =
      -1 / quadraticRadialDenominator a x + 2 * x i ^ 2 / quadraticRadialDenominator a x ^ 2 := by
  rw [coordinatePartial, (cylindricalCapCovector_hasFDerivAt a x i hd).fderiv]
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    Pi.single_eq_same, quadraticRadialDenominatorDerivative_single]
  field_simp [hd]

/-- The scalar curvature of the cap, including the punctured
model at parameter zero. -/
theorem cylindricalCapScalarCurvature_eq (a : ℝ) (x : I → ℝ)
    (hPos : 0 < quadraticRadialDenominator a x) :
    coordinateScalarCurvature (conformalCoordinateMetric (cylindricalCapScale a))
        (coordinateChristoffel (conformalCoordinateMetric (cylindricalCapScale a))) x =
      (Fintype.card I - 1 : ℝ) *
        (2 * (Fintype.card I : ℝ) * a + (Fintype.card I - 2 : ℝ) * (∑ i, x i ^ 2)) /
        quadraticRadialDenominator a x := by
  let d := quadraticRadialDenominator a x
  let s := ∑ i, x i ^ 2
  have hd : d ≠ 0 := hPos.ne'
  have hNear : ∀ᶠ y in 𝓝 x, quadraticRadialDenominator a y ≠ 0 := by
    have hCont := (quadraticRadialDenominator_hasFDerivAt a x).continuousAt
    have hP : quadraticRadialDenominator a x ∈ Set.Ioi (0 : ℝ) := hPos
    exact (hCont.eventually (isOpen_Ioi.eventually_mem hP)).mono (fun _ hy => ne_of_gt hy)
  rw [conformalCoordinateMetric_scalarCurvature_eq_of_eventually (cylindricalCapScale a) x
    (hNear.mono (fun _ hy => div_ne_zero one_ne_zero hy)) (cylindricalCapCovector a)
    (hNear.mono (fun y hy i => cylindricalCapCovector_eq_gradient a y i hy))
    (fun i => (cylindricalCapCovector_hasFDerivAt a x i hd).differentiableAt)]
  have hSum : (∑ i, coordinatePartial (fun y => cylindricalCapCovector a y i) x i) =
      -(Fintype.card I : ℝ) / d + 2 * s / d ^ 2 := by
    simp only [cylindricalCapCovector_partial_diag a x _ hd, d, s, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hNorm : cylindricalCapCovector a x ⬝ᵥ cylindricalCapCovector a x = s / d ^ 2 := by
    unfold dotProduct
    calc
      _ = ∑ i, (1 / d ^ 2) * x i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        change (-x i / d) * (-x i / d) = _
        field_simp [hd]
      _ = _ := by rw [← Finset.mul_sum]; ring
  rw [hSum, hNorm]
  change (1 / d)⁻¹ * _ = _ / d
  field_simp [hd]
  rw [show d = a + s from rfl]
  ring

/-- In dimension at least three, the cap and cylinder have
positive scalar curvature wherever the conformal factor is positive. -/
theorem cylindricalCapScalarCurvature_pos (a : ℝ) (x : I → ℝ)
    (ha : 0 ≤ a) (hDim : 2 < Fintype.card I) (hPos : 0 < quadraticRadialDenominator a x) :
    0 < coordinateScalarCurvature (conformalCoordinateMetric (cylindricalCapScale a))
        (coordinateChristoffel (conformalCoordinateMetric (cylindricalCapScale a))) x := by
  rw [cylindricalCapScalarCurvature_eq a x hPos]
  have hN : (2 : ℝ) < Fintype.card I := by exact_mod_cast hDim
  have hs : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hNumerator : 0 < 2 * (Fintype.card I : ℝ) * a +
      (Fintype.card I - 2 : ℝ) * ∑ i, x i ^ 2 := by
    rcases ha.eq_or_lt with hZero | hA
    · have h : 0 < ∑ i, x i ^ 2 := by simpa [quadraticRadialDenominator, ← hZero] using hPos
      simpa only [← hZero, mul_zero, zero_add] using mul_pos (sub_pos.mpr hN) h
    · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) ((by norm_num : (0 : ℝ) < 2).trans hN)) hA)
        (mul_nonneg (sub_pos.mpr hN).le hs)
  exact div_pos (mul_pos (sub_pos.mpr ((by norm_num : (1 : ℝ) < 2).trans hN)) hNumerator) hPos

/-- The punctured zero-parameter model has constant scalar curvature. -/
theorem puncturedCylinderScalarCurvature_eq (x : I → ℝ) (hx : x ≠ 0) :
    coordinateScalarCurvature (conformalCoordinateMetric (cylindricalCapScale 0))
        (coordinateChristoffel (conformalCoordinateMetric (cylindricalCapScale 0))) x =
      (Fintype.card I - 1 : ℝ) * (Fintype.card I - 2 : ℝ) := by
  have h : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := h
  have hs : 0 < ∑ j, x j ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  rw [cylindricalCapScalarCurvature_eq 0 x (by simpa [quadraticRadialDenominator] using hs)]
  simp only [quadraticRadialDenominator, mul_zero, zero_add, ← mul_assoc]
  exact mul_div_cancel_right₀ _ hs.ne'

end

end Uniruledness.AbelianCover
