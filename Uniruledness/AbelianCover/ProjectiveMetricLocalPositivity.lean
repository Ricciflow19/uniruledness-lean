import Uniruledness.AbelianCover.ProjectiveCoordinatePositivePotential
import Uniruledness.AbelianCover.HermitianLineCurvature
import Uniruledness.AbelianCover.ComplexPositiveFormPullback
import Mathlib.Topology.Algebra.Projectivization

/-!
# The normalized projective metric and positivity under local immersion
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap
open scoped BigOperators ContDiff LinearAlgebra.Projectivization Topology

noncomputable section

variable {I : Type*} [Fintype I]

/-- Scalar multiplication scales the squared homogeneous norm by the
squared norm of the scalar. -/
theorem projectiveHomogeneousNormSq_smul (a : ℂ) (u : I → ℂ) :
    projectiveHomogeneousNormSq (a • u) = Complex.normSq a * projectiveHomogeneousNormSq u := by
  simp only [projectiveHomogeneousNormSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

/-- At a pivot normalized to one, the homogeneous norm is the affine
projective norm of the remaining coordinates. -/
theorem projectiveHomogeneousNormSq_eq_coordinateNorm [DecidableEq I] (u : I → ℂ) (i : I) (hi : u i = 1) :
    projectiveHomogeneousNormSq u = projectiveCoordinateNorm (fun j : {j : I // j ≠ i} => u j.val) := by
  classical
  have h := Finset.sum_erase_add (Finset.univ : Finset I) (fun j => Complex.normSq (u j)) (Finset.mem_univ i)
  have hSum : ∑ j ∈ (Finset.univ : Finset I).erase i, Complex.normSq (u j) =
      ∑ j : {j : I // j ≠ i}, Complex.normSq (u j.val) :=
    Finset.sum_subtype _ (by simp) _
  rw [hSum, hi, Complex.normSq_one] at h
  unfold projectiveHomogeneousNormSq projectiveCoordinateNorm
  exact h.symm.trans (add_comm _ _)

/-- Two homogeneous representatives normalized at their indicated
pivots differ by the value of the first vector at the second pivot. -/
theorem projectiveNormalizedRepresentatives_scale (u v : I → ℂ) (j : I)
    (hj : v j = 1) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : Projectivization.mk ℂ u hu = Projectivization.mk ℂ v hv) :
    u = u j • v ∧ u j ≠ 0 := by
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ u v hu hv).mp h
  have hAj : a = u j := by
    have h := congrFun ha j
    simpa only [Pi.smul_apply, smul_eq_mul, hj, mul_one] using h
  rw [hAj] at ha
  refine ⟨ha.symm,?_⟩
  intro hZero
  rw [hZero, zero_smul] at ha
  exact hu ha.symm

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [Fintype J]

/-- Pullback of two positive coordinate forms by jointly injective
complex-linear maps is positive. -/
theorem positiveOnComplexLines_add_joint_pullback
    (formA : (I → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (formB : (J → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
    (hformA : PositiveOnComplexLines formA) (hformB : PositiveOnComplexLines formB)
    (L : E →L[ℂ] (I → ℂ)) (M : E →L[ℂ] (J → ℂ))
    (hInjective : Function.Injective (fun v => (L v,M v))) :
    PositiveOnComplexLines (formA.compContinuousLinearMap (L.restrictScalars ℝ) +
      formB.compContinuousLinearMap (M.restrictScalars ℝ)) := by
  intro u hu
  have hL : (fun j : Fin 2 => L (![u,Complex.I • u] j)) = ![L u,Complex.I • L u] := by
    funext j
    fin_cases j <;> simp
  have hM : (fun j : Fin 2 => M (![u,Complex.I • u] j)) = ![M u,Complex.I • M u] := by
    funext j
    fin_cases j <;> simp
  change 0 < formA (fun j : Fin 2 => L (![u,Complex.I • u] j)) + formB (fun j : Fin 2 => M (![u,Complex.I • u] j))
  rw [hL,hM]
  by_cases h : L u = 0
  · have hMne : M u ≠ 0 := by
      intro hz
      apply hu
      apply hInjective
      simp [h,hz]
    have hZero : formA ![L u,Complex.I • L u] = 0 := by
      rw [h, smul_zero]
      exact formA.map_eq_zero_of_eq _ (show (![0,0] : Fin 2 → I → ℂ) 0 = ![0,0] 1 by rfl) Fin.zero_ne_one
    rw [hZero, zero_add]
    exact hformB (M u) hMne
  · have hNonneg : 0 ≤ formB ![M u,Complex.I • M u] := by
      by_cases hz : M u = 0
      · rw [hz, smul_zero]
        have hZero := formB.map_eq_zero_of_eq _ (show (![0,0] : Fin 2 → J → ℂ) 0 = ![0,0] 1 by rfl) Fin.zero_ne_one
        rw [hZero]
      · exact (hformB (M u) hz).le
    exact add_pos_of_pos_of_nonneg (hformA (L u) h) hNonneg

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- For two holomorphic affine-coordinate maps whose joint derivative
is injective, the product of the normalized homogeneous densities has
strictly positive curvature on the native complex lines. -/
theorem projectiveMetric_curvature_pos_of_joint_immersion {f : E → I → ℂ} {g : E → J → ℂ} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hInjective : Function.Injective (fun v => (fderiv ℂ f x v, fderiv ℂ g x v))) :
    PositiveOnComplexLines (hermitianLineCurvature (fun y => projectiveCoordinateNorm (f y) *
      projectiveCoordinateNorm (g y)) x) := by
  have hfR : ContDiffAt ℝ 2 f x := (hf.contDiffAt : ContDiffAt ℂ 2 f x).restrict_scalars ℝ
  have hgR : ContDiffAt ℝ 2 g x := (hg.contDiffAt : ContDiffAt ℂ 2 g x).restrict_scalars ℝ
  have hfN : ContDiffAt ℝ 2 (fun y => projectiveCoordinateNorm (f y)) x :=
    (projectiveCoordinateNorm_smooth.contDiffAt.of_le (by simp)).comp x hfR
  have hgN : ContDiffAt ℝ 2 (fun y => projectiveCoordinateNorm (g y)) x :=
    (projectiveCoordinateNorm_smooth.contDiffAt.of_le (by simp)).comp x hgR
  rw [hermitianLineCurvature_mul hfN hgN (projectiveCoordinateNorm_pos (f x)) (projectiveCoordinateNorm_pos (g x))]
  have hF : hermitianLineCurvature (fun y => projectiveCoordinateNorm (f y)) x =
      (extDeriv (complexPotentialOneForm projectiveCoordinatePotential) (f x)).compContinuousLinearMap
        ((fderiv ℂ f x).restrictScalars ℝ) := by
    have hLog : ContDiffAt ℝ 2 projectiveCoordinatePotential (f x) :=
      (projectiveCoordinateNorm_smooth.contDiffAt.of_le (by simp)).log (projectiveCoordinateNorm_pos (f x)).ne'
    exact (extDeriv_complexPotentialOneForm_comp_of_holomorphic hLog hf).trans (by rw [hf.differentiableAt.hasFDerivAt.restrictScalars ℝ |>.fderiv])
  have hG : hermitianLineCurvature (fun y => projectiveCoordinateNorm (g y)) x =
      (extDeriv (complexPotentialOneForm projectiveCoordinatePotential) (g x)).compContinuousLinearMap
        ((fderiv ℂ g x).restrictScalars ℝ) := by
    have hLog : ContDiffAt ℝ 2 projectiveCoordinatePotential (g x) :=
      (projectiveCoordinateNorm_smooth.contDiffAt.of_le (by simp)).log (projectiveCoordinateNorm_pos (g x)).ne'
    exact (extDeriv_complexPotentialOneForm_comp_of_holomorphic hLog hg).trans (by rw [hg.differentiableAt.hasFDerivAt.restrictScalars ℝ |>.fderiv])
  rw [hF,hG]
  exact positiveOnComplexLines_add_joint_pullback _ _ (projectiveCoordinatePotential_complexLine_pos (f x))
    (projectiveCoordinatePotential_complexLine_pos (g x)) _ _ hInjective

end

end Uniruledness.AbelianCover
