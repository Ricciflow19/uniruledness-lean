import Uniruledness.AbelianCover.ConformalEuclideanScalarCurvature
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Scalar curvature of the round stereographic metric
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators ContDiff

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private def stereographicDenominator (x : I → ℝ) : ℝ := 1 + ∑ i, (x i)^2

omit [DecidableEq I] in
private theorem stereographicDenominator_pos (x : I → ℝ) : 0 < stereographicDenominator x :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => sq_nonneg (x i))

/-- The log conformal factor of the unit sphere in stereographic coordinates. -/
def stereographicRoundPotential (x : I → ℝ) : ℝ :=
  Real.log 2 - Real.log (stereographicDenominator x)

/-- The usual round metric in stereographic coordinates. -/
def stereographicRoundMetric (x : I → ℝ) : Matrix I I ℝ :=
  conformalEuclideanMetric stereographicRoundPotential x

private def stereographicDenominatorDerivative (x : I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ i, (2 * x i) • ContinuousLinearMap.proj i

private theorem stereographicDenominator_hasFDerivAt (x : I → ℝ) :
    HasFDerivAt stereographicDenominator (stereographicDenominatorDerivative x) x := by
  have hSquare (i : I) : HasFDerivAt (fun v : I → ℝ => (v i)^2)
      ((2 * x i) • (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ)) x := by
    let L : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hL : HasFDerivAt (fun v : I → ℝ => v i) L x := L.hasFDerivAt
    have h := HasFDerivAt.pow hL 2
    simpa [L, nsmul_eq_mul, show (2 : ℕ) - 1 = 1 by decide] using h
  have hSum := (HasFDerivAt.sum (u := Finset.univ) (fun i _ => hSquare i)).const_add 1
  convert hSum using 1
  · funext y
    simp [stereographicDenominator, Finset.sum_apply]
  · rfl

private theorem stereographicDenominatorDerivative_single (x : I → ℝ) (i : I) :
    stereographicDenominatorDerivative x (Pi.single i 1) = 2 * x i := by
  simp [stereographicDenominatorDerivative, Pi.single_apply, mul_ite]

omit [DecidableEq I] in
private theorem stereographicRoundPotential_contDiffAt (x : I → ℝ) :
    ContDiffAt ℝ 2 stereographicRoundPotential x := by
  have hS : ContDiff ℝ 2 (stereographicDenominator (I := I)) := by
    unfold stereographicDenominator
    exact contDiff_const.add (ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : I => ℝ) i).pow 2)
  exact contDiffAt_const.sub (hS.contDiffAt.log (stereographicDenominator_pos x).ne')

private theorem stereographicRound_gradient (x : I → ℝ) (i : I) :
    coordinatePartial stereographicRoundPotential x i = -2 * x i / stereographicDenominator x := by
  have h := ((stereographicDenominator_hasFDerivAt x).log (stereographicDenominator_pos x).ne').const_sub
    (Real.log 2)
  unfold coordinatePartial stereographicRoundPotential
  rw [h.fderiv]
  simp [stereographicDenominatorDerivative_single, div_eq_mul_inv, mul_comm]

private theorem stereographicRound_hessian_diag (x : I → ℝ) (i : I) :
    coordinateHessian stereographicRoundPotential x i i =
      -2 / stereographicDenominator x + (4 * (x i)^2) / (stereographicDenominator x)^2 := by
  let d := stereographicDenominator x
  let L : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hN := L.hasFDerivAt (x := x) |>.const_mul (-2)
  have hD := stereographicDenominator_hasFDerivAt x
  have hInv := (hasDerivAt_inv (stereographicDenominator_pos x).ne').comp_hasFDerivAt x hD
  have h := (hN.mul hInv).fderiv
  change fderiv ℝ (fun y => -2 * y i * (stereographicDenominator y)⁻¹) x = _ at h
  unfold coordinateHessian
  simp_rw [stereographicRound_gradient]
  unfold coordinatePartial
  simp_rw [div_eq_mul_inv]
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul, stereographicDenominatorDerivative_single]
  change ((-2 : ℝ) * x i) * (-(d ^ 2)⁻¹ * (2 * x i)) + d⁻¹ * (-2 * (Pi.single i 1 : I → ℝ) i) = _
  rw [Pi.single_eq_same]
  ring

omit [DecidableEq I] in
private theorem stereographicRound_scaling (x : I → ℝ) :
    (Real.exp (2 * stereographicRoundPotential x))⁻¹ = (stereographicDenominator x)^2 / 4 := by
  unfold stereographicRoundPotential
  rw [two_mul, Real.exp_add, Real.exp_sub, Real.exp_log (by norm_num : 0 < (2 : ℝ)),
    Real.exp_log (stereographicDenominator_pos x)]
  field_simp [(stereographicDenominator_pos x).ne']
  ring

/-- The unit-round stereographic metric has constant scalar curvature
equal to the dimension times one less than the dimension. -/
theorem stereographicRoundMetric_scalarCurvature (x : I → ℝ) :
    coordinateScalarCurvature stereographicRoundMetric (coordinateChristoffel stereographicRoundMetric) x =
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) := by
  let d := stereographicDenominator x
  let r := ∑ i, (x i)^2
  let n := (Fintype.card I : ℝ)
  have hd : d ≠ 0 := (stereographicDenominator_pos x).ne'
  have hSumHess : ∑ i, coordinateHessian stereographicRoundPotential x i i =
      n * (-2 / d) + 4 * r / d^2 := by
    simp_rw [stereographicRound_hessian_diag]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    rfl
  have hSumGrad : ∑ i, (coordinatePartial stereographicRoundPotential x i)^2 = 4 * r / d^2 := by
    simp_rw [stereographicRound_gradient, div_pow, mul_pow, show (-2 : ℝ)^2 = 4 by norm_num]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    rfl
  unfold stereographicRoundMetric
  rw [coordinateScalarCurvature_conformalEuclideanMetric _ x (stereographicRoundPotential_contDiffAt x),
    stereographicRound_scaling, hSumHess, hSumGrad]
  change d^2 / 4 * (-2 * (n - 1) * (n * (-2 / d) + 4 * r / d^2) -
    (n - 1) * (n - 2) * (4 * r / d^2)) = n * (n - 1)
  field_simp [hd]
  rw [show d = 1 + r from rfl]
  ring

/-- The round stereographic metric has positive scalar curvature in
dimension at least two. -/
theorem stereographicRoundMetric_scalarCurvature_pos (hI : 2 ≤ Fintype.card I) (x : I → ℝ) :
    0 < coordinateScalarCurvature stereographicRoundMetric (coordinateChristoffel stereographicRoundMetric) x := by
  rw [stereographicRoundMetric_scalarCurvature]
  have h : (2 : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hI
  nlinarith

end

end Uniruledness.AbelianCover
