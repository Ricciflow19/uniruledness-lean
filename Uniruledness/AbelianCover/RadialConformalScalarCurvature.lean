import Uniruledness.AbelianCover.ConformalScalarCurvature
import Uniruledness.AbelianCover.RadialQuadraticCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Scalar curvature of a radial conformal potential
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators ContDiff

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev radiusSquared (x : I → ℝ) := quadraticRadialDenominator 0 x

/-- The Euclidean metric with conformal factor `exp (2 * u)`. -/
def expConformalCoordinateMetric (u : (I → ℝ) → ℝ) : (I → ℝ) → Matrix I I ℝ :=
  conformalCoordinateMetric (fun x => Real.exp (2 * u x))

private theorem expConformalCoordinateMetric_scalarCurvature (u : (I → ℝ) → ℝ)
    (hu : ContDiff ℝ 2 u) (x : I → ℝ) :
    coordinateScalarCurvature (expConformalCoordinateMetric u)
      (coordinateChristoffel (expConformalCoordinateMetric u)) x =
      (Real.exp (2 * u x))⁻¹ *
        (-2 * ((Fintype.card I : ℝ) - 1) * (∑ i, coordinatePartial (fun y => coordinatePartial u y i) x i) -
          ((Fintype.card I : ℝ) - 1) * ((Fintype.card I : ℝ) - 2) * (∑ i, (coordinatePartial u x i)^2)) := by
  let q (y : I → ℝ) := Real.exp (2 * u y)
  have hq (y : I → ℝ) : q y ≠ 0 := (Real.exp_pos _).ne'
  have hD (y : I → ℝ) (i : I) :
      coordinatePartial u y i = coordinatePartial q y i / (2 * q y) := by
    have h := (((hu.differentiable (by norm_num)) y).hasFDerivAt.const_mul (2 : ℝ)).exp.fderiv
    change fderiv ℝ q y = q y • (2 : ℝ) • fderiv ℝ u y at h
    unfold coordinatePartial
    rw [h, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp [hq y]
  have hu' : ContDiff ℝ (1 + 1) u := by
    convert hu using 1
    norm_num
  have hReg (i : I) : DifferentiableAt ℝ (fun y => coordinatePartial u y i) x :=
    (((hu'.contDiffAt : ContDiffAt ℝ (1 + 1) u x).fderiv_right_succ.clm_apply contDiffAt_const)).differentiableAt
      (by simp)
  have h := conformalCoordinateMetric_scalarCurvature_eq q hq x (coordinatePartial u) hD hReg
  simpa only [expConformalCoordinateMetric, q, dotProduct, pow_two] using h

private theorem coordinatePartial_radialPotential (v : ℝ → ℝ) (hv : Differentiable ℝ v)
    (x : I → ℝ) (i : I) :
    coordinatePartial (v ∘ quadraticRadialDenominator 0) x i =
      2 * x i * deriv v (radiusSquared x) := by
  have h := ((hv (radiusSquared x)).hasDerivAt.comp_hasFDerivAt x
    (quadraticRadialDenominator_hasFDerivAt 0 x)).fderiv
  unfold coordinatePartial
  rw [h, smul_apply, smul_eq_mul, quadraticRadialDenominatorDerivative_single, mul_comm]

private theorem coordinateHessian_radialPotential_diag (v : ℝ → ℝ)
    (hv : Differentiable ℝ v) (hDv : Differentiable ℝ (deriv v)) (x : I → ℝ) (i : I) :
    coordinatePartial (fun y => coordinatePartial (v ∘ quadraticRadialDenominator 0) y i) x i =
      2 * deriv v (radiusSquared x) + 4 * (x i)^2 * deriv (deriv v) (radiusSquared x) := by
  let L : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hL := (L.hasFDerivAt (x := x)).const_mul 2
  have hDv' := (hDv (radiusSquared x)).hasDerivAt.comp_hasFDerivAt x
    (quadraticRadialDenominator_hasFDerivAt 0 x)
  have h := (hL.mul hDv').fderiv
  change fderiv ℝ (fun y => 2 * y i * deriv v (radiusSquared y)) x = _ at h
  simp_rw [coordinatePartial_radialPotential v hv]
  unfold coordinatePartial
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, quadraticRadialDenominatorDerivative_single]
  change 2 * x i * (deriv (deriv v) (radiusSquared x) * (2 * x i)) +
    deriv v (radiusSquared x) * (2 * (Pi.single i 1 : I → ℝ) i) = _
  rw [Pi.single_eq_same]
  ring

/-- Scalar curvature for a conformal metric whose potential is a
smooth function of the squared Euclidean radius. -/
theorem coordinateScalarCurvature_radialPotential (v : ℝ → ℝ) (hv : ContDiff ℝ 2 v) (x : I → ℝ) :
    let u := v ∘ (quadraticRadialDenominator 0 : (I → ℝ) → ℝ)
    let n := (Fintype.card I : ℝ)
    let s := radiusSquared x
    coordinateScalarCurvature (expConformalCoordinateMetric u) (coordinateChristoffel (expConformalCoordinateMetric u)) x =
      (Real.exp (2 * v s))⁻¹ * (n - 1) *
        (-4 * n * deriv v s - 8 * s * deriv (deriv v) s - 4 * (n - 2) * s * (deriv v s)^2) := by
  intro u n s
  have hv' : ContDiff ℝ (1 + 1) v := by
    convert hv using 1
    norm_num
  have hv0 := hv.differentiable (by simp)
  have hv1 := (contDiff_succ_iff_deriv.mp hv').2.2.differentiable (by simp)
  have hRadius : ContDiff ℝ 2 (quadraticRadialDenominator (I := I) 0) := by
    unfold quadraticRadialDenominator
    exact contDiff_const.add (ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : I => ℝ) i).pow 2)
  have hR : (∑ i, (x i)^2) = s := by simp [s, quadraticRadialDenominator]
  have hL : (∑ i, coordinatePartial (fun y => coordinatePartial u y i) x i) =
      n * (2 * deriv v s) + 4 * s * deriv (deriv v) s := by
    unfold u
    simp_rw [coordinateHessian_radialPotential_diag v hv0 hv1]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hR]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change n * 2 * deriv v s + 4 * s * deriv (deriv v) s = _
    ring
  have hG : (∑ i, (coordinatePartial u x i)^2) = 4 * s * (deriv v s)^2 := by
    unfold u
    simp_rw [coordinatePartial_radialPotential v hv0, mul_pow, show (2 : ℝ)^2 = 4 by norm_num]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hR]
  rw [expConformalCoordinateMetric_scalarCurvature _ (hv.comp hRadius) x, hL, hG]
  change (Real.exp (2 * v s))⁻¹ *
    (-2 * (n - 1) * (n * (2 * deriv v s) + 4 * s * deriv (deriv v) s) -
      (n - 1) * (n - 2) * (4 * s * (deriv v s)^2)) = _
  ring

end

end Uniruledness.AbelianCover
