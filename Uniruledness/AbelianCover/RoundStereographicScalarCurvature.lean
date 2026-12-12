import Uniruledness.AbelianCover.ConformalScalarCurvature
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Scalar curvature of the round metric in stereographic coordinates
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private def stereographicDenominator (x : I → ℝ) : ℝ := 1 + ∑ i, x i ^ 2

omit [DecidableEq I] in
private theorem stereographicDenominator_pos (x : I → ℝ) :
    0 < stereographicDenominator x :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _ => sq_nonneg (x i)))

/-- The conformal factor of the unit round sphere in stereographic
coordinates on the complement of a pole. -/
def roundStereographicScale (x : I → ℝ) : ℝ := 4 / stereographicDenominator x ^ 2

private def roundStereographicCovector (x : I → ℝ) (i : I) : ℝ :=
  -2 * x i / stereographicDenominator x

private def stereographicDenominatorDerivative (x : I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ i, (2 * x i) • ContinuousLinearMap.proj i

omit [DecidableEq I] in
private theorem stereographicDenominator_hasFDerivAt (x : I → ℝ) :
    HasFDerivAt stereographicDenominator (stereographicDenominatorDerivative x) x := by
  have h (i : I) : HasFDerivAt (fun y : I → ℝ => y i ^ 2)
      ((2 * x i) • (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ)) x := by
    simpa using ((ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
  change HasFDerivAt (fun y => 1 + ∑ i, y i ^ 2) (stereographicDenominatorDerivative x) x
  exact (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)).const_add 1

private theorem stereographicDenominatorDerivative_single (x : I → ℝ) (i : I) :
    stereographicDenominatorDerivative x (Pi.single i 1) = 2 * x i := by
  simp [stereographicDenominatorDerivative, Pi.single_apply, mul_ite]

omit [DecidableEq I] in
private theorem hasFDerivAt_quotient {f g : (I → ℝ) → ℝ} {x : I → ℝ}
    {F G : (I → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G x)
    (hn : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y) ((g x)⁻¹ • F + (f x * (-(g x ^ 2)⁻¹)) • G) x := by
  have hi := (hasFDerivAt_inv hn).comp x hg
  have h := hf.fun_mul hi
  have hMaps : ((g x)⁻¹ • F + (f x * (-(g x ^ 2)⁻¹)) • G) =
      f x • (ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹) ∘SL G) + (g x)⁻¹ • F := by
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    ring
  rw [hMaps]
  simpa only [Function.comp_apply, div_eq_mul_inv] using h

private theorem roundStereographicCovector_eq_gradient (x : I → ℝ) (i : I) :
    roundStereographicCovector x i = coordinatePartial roundStereographicScale x i / (2 * roundStereographicScale x) := by
  let d := stereographicDenominator x
  have hd : d ≠ 0 := (stereographicDenominator_pos x).ne'
  have hScale := hasFDerivAt_quotient (hasFDerivAt_const (4 : ℝ) x)
    ((stereographicDenominator_hasFDerivAt x).pow 2) (pow_ne_zero 2 hd)
  unfold roundStereographicCovector coordinatePartial roundStereographicScale
  rw [hScale.fderiv]
  simp only [add_apply, smul_apply, zero_apply, smul_eq_mul, nsmul_eq_mul,
    stereographicDenominatorDerivative_single, Nat.reduceSub, pow_one]
  dsimp only [d] at hd
  field_simp [hd]
  ring

private theorem roundStereographicCovector_diff (x : I → ℝ) (i : I) :
    DifferentiableAt ℝ (fun y => roundStereographicCovector y i) x := by
  unfold roundStereographicCovector
  exact (hasFDerivAt_quotient
    (((ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul (-2))
    (stereographicDenominator_hasFDerivAt x) (stereographicDenominator_pos x).ne').differentiableAt

private theorem roundStereographicCovector_partial_diag (x : I → ℝ) (i : I) :
    coordinatePartial (fun y => roundStereographicCovector y i) x i =
      -2 / stereographicDenominator x + 4 * x i ^ 2 / stereographicDenominator x ^ 2 := by
  let d := stereographicDenominator x
  have hd : d ≠ 0 := (stereographicDenominator_pos x).ne'
  have hDiv := hasFDerivAt_quotient
    (((ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul (-2))
    (stereographicDenominator_hasFDerivAt x) hd
  change fderiv ℝ (fun y => -2 * (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ) y /
      stereographicDenominator y) x (Pi.single i 1) = _
  rw [hDiv.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    Pi.single_eq_same, mul_one, stereographicDenominatorDerivative_single]
  dsimp only [d] at hd
  field_simp [hd]
  ring

/-- The round stereographic metric has constant scalar curvature
`n(n-1)`, with `n` the real dimension. -/
theorem roundStereographicScalarCurvature (x : I → ℝ) :
    coordinateScalarCurvature (conformalCoordinateMetric roundStereographicScale)
        (coordinateChristoffel (conformalCoordinateMetric roundStereographicScale)) x =
      (Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ) := by
  have hScale (y : I → ℝ) : roundStereographicScale y ≠ 0 :=
    div_ne_zero (by norm_num) (pow_ne_zero 2 (stereographicDenominator_pos y).ne')
  rw [conformalCoordinateMetric_scalarCurvature_eq roundStereographicScale hScale x
    roundStereographicCovector roundStereographicCovector_eq_gradient (roundStereographicCovector_diff x)]
  let s := ∑ i, x i ^ 2
  let d := stereographicDenominator x
  have hd : d ≠ 0 := (stereographicDenominator_pos x).ne'
  have hSum : (∑ i, coordinatePartial (fun y => roundStereographicCovector y i) x i) =
      -2 * (Fintype.card I : ℝ) / d + (4 * s) / d ^ 2 := by
    simp only [roundStereographicCovector_partial_diag, d, s, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hNorm : roundStereographicCovector x ⬝ᵥ roundStereographicCovector x = (4 * s) / d ^ 2 := by
    unfold dotProduct
    calc
      _ = ∑ i, (4 / d ^ 2) * x i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        change (-2 * x i / d) * (-2 * x i / d) = _
        field_simp [hd]
        ring
      _ = _ := by rw [← Finset.mul_sum]; ring
  rw [hSum, hNorm]
  change (4 / d ^ 2)⁻¹ * _ = _
  field_simp [hd]
  rw [show d = 1 + s from rfl]
  ring

/-- The unit round metric has positive scalar curvature in dimension at least two. -/
theorem roundStereographicScalarCurvature_pos (x : I → ℝ) (hDim : 1 < Fintype.card I) :
    0 < coordinateScalarCurvature (conformalCoordinateMetric roundStereographicScale)
        (coordinateChristoffel (conformalCoordinateMetric roundStereographicScale)) x := by
  rw [roundStereographicScalarCurvature]
  have h : (1 : ℝ) < (Fintype.card I : ℝ) := by exact_mod_cast hDim
  exact mul_pos (zero_lt_one.trans h) (sub_pos.mpr h)

end

end Uniruledness.AbelianCover
