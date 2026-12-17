import Uniruledness.AbelianCover.RadialConformalScalarCurvature
import Uniruledness.AbelianCover.TorpedoConformalProfile
import Uniruledness.AbelianCover.CoordinateMetricRegularity
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# A positive-scalar-curvature cap with a cylindrical conformal factor
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators ContDiff

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The conformally Euclidean metric obtained from the radial cap profile. -/
def torpedoConformalMetric (x : I → ℝ) : Matrix I I ℝ :=
  expConformalCoordinateMetric (torpedoConformalPotential ∘ (quadraticRadialDenominator 0)) x

private theorem torpedoProfileHeight_deriv_add (s : ℝ) :
    deriv torpedoProfileHeight s = torpedoProfileAverage s + s * deriv torpedoProfileAverage s := by
  have hEq : torpedoProfileHeight = fun t => t * torpedoProfileAverage t :=
    funext torpedoProfileHeight_eq_mul_average
  rw [hEq]
  have h := ((hasDerivAt_id s).fun_mul
    ((torpedoProfileAverage_contDiff.differentiable (by simp)) s).hasDerivAt).deriv
  simpa [add_comm] using h

/-- The scalar curvature separates into a nonnegative height
derivative and a strictly positive radial contribution. -/
theorem torpedoConformalMetric_scalarCurvature (x : I → ℝ) :
    let s := (quadraticRadialDenominator 0) x
    let n : ℝ := Fintype.card I
    coordinateScalarCurvature torpedoConformalMetric (coordinateChristoffel torpedoConformalMetric) x =
      (Real.exp (2 * torpedoConformalPotential s))⁻¹ * (n - 1) *
        (4 * deriv torpedoProfileHeight s + (n - 2) * torpedoProfileAverage s * (2 - torpedoProfileHeight s)) := by
  intro s n
  have hD : deriv torpedoConformalPotential = fun t => -(1 / 2 : ℝ) * torpedoProfileAverage t :=
    funext fun t => (torpedoConformalPotential_hasDerivAt t).deriv
  have hDD : deriv (deriv torpedoConformalPotential) s = -(1 / 2 : ℝ) * deriv torpedoProfileAverage s := by
    rw [hD]
    exact (((torpedoProfileAverage_contDiff.differentiable (by simp)) s).hasDerivAt.const_mul _).deriv
  have hV : ContDiff ℝ 2 torpedoConformalPotential := torpedoConformalPotential_contDiff.of_le (by simp)
  unfold torpedoConformalMetric
  rw [coordinateScalarCurvature_radialPotential _ hV x]
  change (Real.exp (2 * torpedoConformalPotential s))⁻¹ * (n - 1) *
    (-4 * n * deriv torpedoConformalPotential s - 8 * s * deriv (deriv torpedoConformalPotential) s -
      4 * (n - 2) * s * (deriv torpedoConformalPotential s)^2) = _
  rw [hDD, torpedoProfileHeight_deriv_add s, torpedoProfileHeight_eq_mul_average s, hD]
  ring

/-- The cap metric has positive scalar curvature in dimension at least three. -/
theorem torpedoConformalMetric_scalarCurvature_pos (hI : 3 ≤ Fintype.card I) (x : I → ℝ) :
    0 < coordinateScalarCurvature torpedoConformalMetric (coordinateChristoffel torpedoConformalMetric) x := by
  rw [torpedoConformalMetric_scalarCurvature]
  let s := (quadraticRadialDenominator 0) x
  let n : ℝ := Fintype.card I
  have hN : 3 ≤ n := by
    change (3 : ℝ) ≤ (Fintype.card I : ℝ)
    exact_mod_cast hI
  have hs : 0 ≤ s := by
    simpa [s, quadraticRadialDenominator] using (Finset.sum_nonneg (fun i _ => sq_nonneg (x i)))
  have hA := torpedoProfileAverage_pos s
  have hH := torpedoProfileHeight_le_one hs
  have hd := deriv_torpedoProfileHeight_nonneg s
  have hTerm : 0 < (n - 2) * torpedoProfileAverage s * (2 - torpedoProfileHeight s) :=
    mul_pos (mul_pos (by linarith) hA) (by linarith)
  exact mul_pos (mul_pos (inv_pos.mpr (Real.exp_pos _)) (by linarith))
    (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hd) hTerm)

/-- At every point, the radial cap defines a positive definite metric. -/
theorem torpedoConformalMetric_posDef (x : I → ℝ) : (torpedoConformalMetric x).PosDef := by
  exact Matrix.PosDef.smul Matrix.PosDef.one (Real.exp_pos _)

/-- The cap metric is smooth everywhere, including its center. -/
theorem torpedoConformalMetric_contDiff (i j : I) :
    ContDiff ℝ ∞ (fun x => torpedoConformalMetric x i j) := by
  have hR : ContDiff ℝ ∞ (quadraticRadialDenominator (I := I) 0) := by
    unfold quadraticRadialDenominator
    exact contDiff_const.add (ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : I => ℝ) i).pow 2)
  have hV := torpedoConformalPotential_contDiff.comp hR
  exact ((contDiff_const.mul hV).exp).mul contDiff_const

/-- The local surgery model has positive scalar curvature when the
normal cap of dimension at least three is combined with a flat factor. -/
theorem torpedoFlatProduct_scalarCurvature_pos {J : Type*} [Fintype J] [DecidableEq J]
    (hI : 3 ≤ Fintype.card I) (x : I ⊕ J → ℝ) :
    let g := productCoordinateMetric torpedoConformalMetric (fun _ => (1 : Matrix J J ℝ))
    0 < coordinateScalarCurvature g (coordinateChristoffel g) x := by
  have hReg (i j : I) : ContDiffAt ℝ 2 (fun y => torpedoConformalMetric y i j) (firstCoordinateProjection x) :=
    (torpedoConformalMetric_contDiff i j).contDiffAt.of_le (by simp)
  have hU : IsUnit (torpedoConformalMetric (firstCoordinateProjection x)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (torpedoConformalMetric_posDef _).isUnit
  have h := coordinateScalarCurvature_product_const_of_contDiffAt torpedoConformalMetric
    (1 : Matrix J J ℝ) x hReg hU (by simp)
  dsimp only
  rw [h]
  exact torpedoConformalMetric_scalarCurvature_pos hI _

end

end Uniruledness.AbelianCover
