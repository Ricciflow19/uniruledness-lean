import Uniruledness.AbelianCover.CoordinateMetricGerms
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Constant rescaling of a coordinate metric
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev V := I → ℝ
private abbrev Mat := Matrix I I ℝ

private theorem metricCoordinateDerivative_const_smul (c : ℝ) (g : V (I := I) → Mat (I := I))
    (x : V (I := I)) (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) (k i j : I) :
    metricCoordinateDerivative (fun y => c • g y) x k i j = c * metricCoordinateDerivative g x k i j := by
  simp only [metricCoordinateDerivative, coordinatePartial, Matrix.smul_apply, smul_eq_mul]
  rw [fderiv_const_mul (hg i j), smul_apply, smul_eq_mul]

private theorem coordinateInverse_const_smul (c : ℝ) (A : Mat (I := I))
    (hc : c ≠ 0) (hA : IsUnit A.det) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  letI : Invertible c := invertibleOfNonzero hc
  rw [Matrix.inv_smul _ _ hA, invOf_eq_inv]

/-- A constant rescaling leaves the coordinate Levi-Civita connection
unchanged at a nonsingular point. -/
theorem coordinateChristoffel_const_smul (c : ℝ) (g : V (I := I) → Mat (I := I)) (x : V (I := I))
    (hc : c ≠ 0) (hDet : IsUnit (g x).det) (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) :
    coordinateChristoffel (fun y => c • g y) x = coordinateChristoffel g x := by
  funext k i j
  unfold coordinateChristoffel
  rw [coordinateInverse_const_smul c (g x) hc hDet]
  apply congrArg ((1 / 2 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro l _
  simp only [metricCoordinateDerivative_const_smul c g x hg, Matrix.smul_apply, smul_eq_mul]
  field_simp [hc]

/-- Scalar curvature rescales by the inverse constant for a
nonsingular metric on a neighborhood of the point. -/
theorem coordinateScalarCurvature_const_smul (c : ℝ) (g : V (I := I) → Mat (I := I)) (x : V (I := I))
    (hc : c ≠ 0)
    (hg : ∀ᶠ y in 𝓝 x, IsUnit (g y).det ∧ ∀ i j, DifferentiableAt ℝ (fun z => g z i j) y) :
    coordinateScalarCurvature (fun y => c • g y) (coordinateChristoffel (fun y => c • g y)) x =
      c⁻¹ * coordinateScalarCurvature g (coordinateChristoffel g) x := by
  have hΓ : coordinateChristoffel (fun y => c • g y) =ᶠ[𝓝 x] coordinateChristoffel g :=
    hg.mono fun y hy => coordinateChristoffel_const_smul c g y hc hy.1 hy.2
  have hDΓ : connectionCoordinateDerivative (coordinateChristoffel (fun y => c • g y)) x =
      connectionCoordinateDerivative (coordinateChristoffel g) x := by
    funext l k i j
    have h : (fun y => coordinateChristoffel (fun z => c • g z) y k i j) =ᶠ[𝓝 x]
        fun y => coordinateChristoffel g y k i j :=
      hΓ.mono fun y hy => congrFun (congrFun (congrFun hy k) i) j
    unfold connectionCoordinateDerivative coordinatePartial
    rw [h.fderiv_eq (𝕜 := ℝ)]
  unfold coordinateScalarCurvature
  rw [hΓ.self_of_nhds, hDΓ]
  change ((c • g x)⁻¹ * ricciFromConnection
    (coordinateChristoffel g x) (connectionCoordinateDerivative (coordinateChristoffel g) x)).trace = _
  rw [coordinateInverse_const_smul c (g x) hc hg.self_of_nhds.1,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

end

end Uniruledness.AbelianCover
