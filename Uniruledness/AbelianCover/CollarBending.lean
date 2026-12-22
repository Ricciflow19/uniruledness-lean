import Mathlib.Analysis.Calculus.Deriv.Mul
import Uniruledness.AbelianCover.CollarScalarCurvature

/-!
# Scalar curvature under bending a unit-speed collar
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped ContDiff Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev V := I → ℝ

/-- Assemble the radial coordinate and the coordinates of a slice point. -/
def collarCoordinatePoint (t : ℝ) (x : V (I := I)) : PUnit.{1} ⊕ I → ℝ := Sum.elim (fun _ => t) x

omit [Fintype I] [DecidableEq I] in
@[simp] theorem collarCoordinateComponents_point (t : ℝ) (x : V (I := I)) :
    collarCoordinateComponents (collarCoordinatePoint t x) = (t, x) := rfl

private theorem deriv_reparametrized_shape {f F r : ℝ → ℝ} {t : ℝ}
    (hEq : f =ᶠ[𝓝 t] fun s => deriv r s * F (r s))
    (hF : DifferentiableAt ℝ F (r t)) (hR : ContDiffAt ℝ 2 r t) :
    deriv f t = (deriv r t)^2 * deriv F (r t) + deriv (deriv r) t * F (r t) := by
  have hD : ContDiffAt ℝ 1 (deriv r) t := (hR.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hr := hR.differentiableAt (by norm_num)
  rw [hEq.deriv_eq]
  change deriv (fun s => deriv r s * (F ∘ r) s) t = _
  rw [deriv_fun_mul (hD.differentiableAt (by norm_num)) (hF.comp t hr)]
  change _ + _ * deriv (F ∘ r) t = _
  rw [deriv_comp t hF hr]
  simp only [Function.comp_apply]
  ring

omit [Fintype I] [DecidableEq I] in
private theorem collarSliceMetricDerivative_reparametrize
    (h : ℝ → V (I := I) → Matrix I I ℝ) (r : ℝ → ℝ) (t : ℝ) (x : V (I := I))
    (hr : DifferentiableAt ℝ r t) (hh : ∀ i j, DifferentiableAt ℝ (fun q => h q x i j) (r t)) :
    collarSliceMetricDerivative (fun s => h (r s)) t x = deriv r t • collarSliceMetricDerivative h (r t) x := by
  ext i j
  simp only [collarSliceMetricDerivative, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  change deriv ((fun q => h q x i j) ∘ r) t = _
  rw [deriv_comp t (hh i j) hr, mul_comm]

private theorem collarReparametrize_jet (h : ℝ → V (I := I) → Matrix I I ℝ)
    (r : ℝ → ℝ) (t : ℝ) (x : V (I := I)) (hr : ContDiffAt ℝ 2 r t)
    (hh : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × V (I := I) => h p.1 p.2 i j) (r t, x)) :
    ∀ᶠ s in 𝓝 t,
      collarShapeOperator (fun q => h (r q)) s x = deriv r s • collarShapeOperator h (r s) x ∧
      collarNormalConnection (fun q => h (r q)) s x = deriv r s • collarNormalConnection h (r s) x := by
  have hJoint : ∀ᶠ p in 𝓝 (r t, x), ∀ i j,
      ContDiffAt ℝ 2 (fun q : ℝ × V (I := I) => h q.1 q.2 i j) p :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (hh i j).eventually (by norm_num)
  have hPull : ContinuousAt (fun s => (r s, x)) t := hr.continuousAt.prodMk continuousAt_const
  filter_upwards [hr.eventually (by norm_num), hPull.eventually hJoint] with s hr' hNear
  have hSlice (i j : I) : DifferentiableAt ℝ (fun q => h q x i j) (r s) :=
    ((hNear i j).comp₂ contDiffAt_id contDiffAt_const).differentiableAt (by norm_num)
  have hD := collarSliceMetricDerivative_reparametrize h r s x (hr'.differentiableAt (by norm_num)) hSlice
  constructor
  · simp only [collarShapeOperator, hD, Matrix.mul_smul, smul_smul]
    rw [mul_comm (1 / 2 : ℝ)]
  · simp only [collarNormalConnection, hD, smul_smul]
    rw [mul_comm (-(1 / 2 : ℝ))]

set_option maxHeartbeats 2400000 in
/-- Replacing the radial variable by `r(s)` while keeping the unit radial
coefficient gives the collar-bending scalar-curvature identity. -/
theorem coordinateScalarCurvature_collar_reparametrize (h : ℝ → V (I := I) → Matrix I I ℝ)
    (r : ℝ → ℝ) (t : ℝ) (x : V (I := I))
    (hSymm : ∀ s y i j, h s y i j = h s y j i)
    (hh : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × V (I := I) => h p.1 p.2 i j) (r t, x))
    (hDet : IsUnit (h (r t) x).det) (hr : ContDiffAt ℝ 2 r t) :
    let g := collarCoordinateMetric h
    let g' := collarCoordinateMetric (fun s => h (r s))
    (coordinateScalarCurvature g' (coordinateChristoffel g') (collarCoordinatePoint t x)) =
      (deriv r t)^2 * coordinateScalarCurvature g (coordinateChristoffel g) (collarCoordinatePoint (r t) x) +
        (1 - (deriv r t)^2) * coordinateScalarCurvature (h (r t)) (coordinateChristoffel (h (r t))) x -
        2 * deriv (deriv r) t * (collarShapeOperator h (r t) x).trace := by
  let h' (s : ℝ) := h (r s)
  have hReg (i j : I) : ContDiffAt ℝ 2 (fun p : ℝ × V (I := I) => h' p.1 p.2 i j)
      (collarCoordinateComponents (collarCoordinatePoint t x)) := by
    rw [collarCoordinateComponents_point]
    have hR : ContDiffAt ℝ 2 (fun p : ℝ × V (I := I) => r p.1) (t, x) := hr.comp (t, x) contDiffAt_fst
    exact (hh i j).comp₂ hR contDiffAt_snd
  have hOld := coordinateScalarCurvature_collar h (collarCoordinatePoint (r t) x) hSymm
    (by simpa only [collarCoordinateComponents_point] using hh)
    (by simpa only [collarCoordinateComponents_point] using hDet)
  have hNew := coordinateScalarCurvature_collar h' (collarCoordinatePoint t x) (fun s => hSymm (r s)) hReg
    (by simpa only [collarCoordinateComponents_point] using hDet)
  simp only [collarCoordinateComponents_point] at hOld hNew
  have hH := collarReparametrize_jet h r t x hr hh
  obtain ⟨hS, hT⟩ := hH.self_of_nhds
  have hDS : (Matrix.of fun i j => deriv (fun s => collarShapeOperator h' s x i j) t) =
      (deriv r t)^2 • (Matrix.of fun i j => deriv (fun s => collarShapeOperator h s x i j) (r t)) +
        deriv (deriv r) t • collarShapeOperator h (r t) x := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    apply deriv_reparametrized_shape ?_ ?_ hr
    · exact hH.mono fun s hs => congrArg (fun A : Matrix I I ℝ => A i j) hs.1
    · exact ((collarShapeOperator_contDiffAt h (r t, x) hh hDet i j).comp₂
        contDiffAt_id contDiffAt_const).differentiableAt (by norm_num)
  have hDT : (Matrix.of fun i j => deriv (fun s => collarNormalConnection h' s x i j) t) =
      (deriv r t)^2 • (Matrix.of fun i j => deriv (fun s => collarNormalConnection h s x i j) (r t)) +
        deriv (deriv r) t • collarNormalConnection h (r t) x := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    apply deriv_reparametrized_shape ?_ ?_ hr
    · exact hH.mono fun s hs => congrArg (fun A : Matrix I I ℝ => A i j) hs.2
    · exact ((collarNormalConnection_contDiffAt h (r t, x) i j (hh i j)).comp₂
        contDiffAt_id contDiffAt_const).differentiableAt (by norm_num)
  change coordinateScalarCurvature (collarCoordinateMetric h') _ _ = _
  rw [hNew, hOld, hS, hT, hDS, hDT]
  exact collarScalarCurvatureExpression_reparametrize _ _ _ _ _ _
    (collarNormalConnection_shape_relation h (r t) x) _ _

/-- Lower bounds on the collar and slice curvatures give a lower bound
for the bend after subtracting its mean-curvature error. -/
theorem coordinateScalarCurvature_collar_bending_lower_bound (h : ℝ → V (I := I) → Matrix I I ℝ)
    (r : ℝ → ℝ) (t : ℝ) (x : V (I := I))
    (hSymm : ∀ s y i j, h s y i j = h s y j i)
    (hh : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × V (I := I) => h p.1 p.2 i j) (r t, x))
    (hDet : IsUnit (h (r t) x).det) (hr : ContDiffAt ℝ 2 r t) (hSpeed : |deriv r t| ≤ 1)
    {A B H : ℝ}
    (hCollar : A ≤ coordinateScalarCurvature (collarCoordinateMetric h)
      (coordinateChristoffel (collarCoordinateMetric h)) (collarCoordinatePoint (r t) x))
    (hSlice : B ≤ coordinateScalarCurvature (h (r t)) (coordinateChristoffel (h (r t))) x)
    (hShape : |(collarShapeOperator h (r t) x).trace| ≤ H) :
    let g' := collarCoordinateMetric (fun s => h (r s))
    (deriv r t)^2 * A + (1 - (deriv r t)^2) * B - 2 * |deriv (deriv r) t| * H ≤
      coordinateScalarCurvature g' (coordinateChristoffel g') (collarCoordinatePoint t x) := by
  dsimp only
  rw [coordinateScalarCurvature_collar_reparametrize h r t x hSymm hh hDet hr]
  have hV : 0 ≤ 1 - (deriv r t)^2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr hSpeed)
  apply sub_le_sub
  · exact add_le_add (mul_le_mul_of_nonneg_left hCollar (sq_nonneg _)) (mul_le_mul_of_nonneg_left hSlice hV)
  · have hErr := le_abs_self (2 * deriv (deriv r) t * (collarShapeOperator h (r t) x).trace)
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at hErr
    exact hErr.trans (mul_le_mul_of_nonneg_left hShape (mul_nonneg (by norm_num) (abs_nonneg _)))

end

end Uniruledness.AbelianCover
