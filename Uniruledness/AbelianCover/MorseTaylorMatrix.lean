import Uniruledness.AbelianCover.CoordinateMetricBilinearForm
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! A smooth symmetric coefficient matrix for Taylor's formula at a critical point. -/

namespace Uniruledness.AbelianCover

open Filter Matrix MeasureTheory Metric Set
open scoped ContDiff Matrix.Norms.Operator Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev V (I : Type*) := I → ℝ
private abbrev Mat (I : Type*) := Matrix I I ℝ
private abbrev Form (I : Type*) [Fintype I] := V I →L[ℝ] V I →L[ℝ] ℝ

-- The norm topology is needed for the e-norm used by the Bochner integral.
local instance (priority := 2000) : TopologicalSpace (Mat I) :=
  (Matrix.linftyOpNormedAddCommGroup (m := I) (n := I) (α := ℝ)).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

set_option backward.isDefEq.respectTransparency false in
private def hessianCoefficients : Form I →L[ℝ] Mat I := by
  letI : FiniteDimensional ℝ (V I →L[ℝ] ℝ) := ContinuousLinearMap.finiteDimensional
  letI : FiniteDimensional ℝ (Form I) := ContinuousLinearMap.finiteDimensional
  let L : Form I →ₗ[ℝ] Mat I :=
    { toFun := fun A i j => A (Pi.single i 1) (Pi.single j 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨L, ?_⟩
  change Continuous (L : Form I → Mat I)
  exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := Form I) (F' := Mat I) L

/-- The Hessian matrix in the coordinate basis of a real finite
dimensional vector space. -/
def morseHessianMatrix (f : V I → ℝ) (x : V I) : Mat I :=
  hessianCoefficients (fderiv ℝ (fderiv ℝ f) x)

/-- The Hessian coefficients represent the second Fréchet derivative. -/
theorem morseHessianMatrix_pair (f : V I → ℝ) (x v w : V I) :
    v ⬝ᵥ (morseHessianMatrix f x *ᵥ w) = fderiv ℝ (fderiv ℝ f) x v w := by
  let H := fderiv ℝ (fderiv ℝ f) x
  have hEq : coordinateMetricBilinearForm (morseHessianMatrix f x) = H := by
    have hLin (i : I) : coordinateMetricBilinearForm (morseHessianMatrix f x) (Pi.single i 1) = H (Pi.single i 1) := by
      apply ContinuousLinearMap.coe_injective
      apply (Pi.basisFun ℝ I).ext
      intro j
      simp only [Pi.basisFun_apply, ContinuousLinearMap.coe_coe]
      change _ = morseHessianMatrix f x i j
      exact coordinateMetricBilinearForm_single (morseHessianMatrix f x) i j
    apply ContinuousLinearMap.coe_injective
    apply (Pi.basisFun ℝ I).ext
    simpa only [Pi.basisFun_apply, ContinuousLinearMap.coe_coe] using hLin
  rw [← coordinateMetricBilinearForm_apply, hEq]

private theorem morseHessianMatrix_isSymm (f : V I → ℝ) (x : V I) (hf : ContDiffAt ℝ 2 f x) :
    (morseHessianMatrix f x).IsSymm := by
  ext i j
  change (fderiv ℝ (fderiv ℝ f) x) (Pi.single j 1) (Pi.single i 1) =
    (fderiv ℝ (fderiv ℝ f) x) (Pi.single i 1) (Pi.single j 1)
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (Pi.single j 1) (Pi.single i 1)

/-- The integral form of the second-order Taylor coefficient. -/
def morseTaylorMatrix (f : V I → ℝ) (x : V I) : Mat I :=
  ∫ t in (0 : ℝ)..1, (1 - t) • morseHessianMatrix f (t • x)

omit [DecidableEq I] in
private theorem line_in_ball {r : ℝ} {x : V I} (hx : x ∈ ball (0 : V I) r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ ball (0 : V I) r := by
  rw [mem_ball, dist_zero_right] at hx ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hx

private theorem morseHessianMatrix_contDiffOn_ball {f : V I → ℝ} {r : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball (0 : V I) r)) :
    ContDiffOn ℝ ∞ (morseHessianMatrix f) (ball (0 : V I) r) := by
  have hD := hf.fderiv_of_isOpen (m := ∞) isOpen_ball (by simp)
  have hD₂ := hD.fderiv_of_isOpen (m := ∞) isOpen_ball (by simp)
  exact (hessianCoefficients (I := I)).contDiff.comp_contDiffOn hD₂

set_option maxHeartbeats 2400000 in
/-- The coefficient field in the integral remainder is smooth on the
same ball as the original function. -/
theorem morseTaylorMatrix_contDiffOn_ball {f : V I → ℝ} {r : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball (0 : V I) r)) :
    ContDiffOn ℝ ∞ (morseTaylorMatrix f) (ball (0 : V I) r) := by
  have hH := morseHessianMatrix_contDiffOn_ball hf
  have hS : ContDiff ℝ ∞ (fun z : V I × ℝ => z.2 • z.1) := contDiff_snd.smul contDiff_fst
  have hT : MapsTo (fun z : V I × ℝ => z.2 • z.1) (ball (0 : V I) r ×ˢ Icc (0 : ℝ) 1) (ball (0 : V I) r) :=
    fun _ h => line_in_ball h.1 h.2
  have hI : ContDiffOn ℝ ∞ (fun z : V I × ℝ => (1 - z.2) • morseHessianMatrix f (z.2 • z.1))
      (ball (0 : V I) r ×ˢ Icc (0 : ℝ) 1) :=
    (contDiff_const.sub contDiff_snd).contDiffOn.smul (hH.comp hS.contDiffOn hT)
  have h := ContDiffOn.parametric_integral (μ := volume) (f := fun (x : V I) (t : ℝ) =>
    (1 - t) • morseHessianMatrix f (t • x)) isOpen_ball isCompact_Icc Ioc_subset_Icc_self hI measure_Ioc_lt_top.ne
  have hEq : morseTaylorMatrix f = (fun x => ∫ (a : ℝ) in Ioc 0 1, (1 - a) • morseHessianMatrix f (a • x)) := by
    funext x
    exact intervalIntegral.integral_of_le zero_le_one
  rwa [hEq]

private theorem morseTaylorIntegrand_intervalIntegrable {f : V I → ℝ} {r : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball (0 : V I) r)) {x : V I} (hx : x ∈ ball (0 : V I) r) :
    IntervalIntegrable (fun t : ℝ => (1 - t) • morseHessianMatrix f (t • x)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  apply (continuous_const.sub continuous_id).continuousOn.smul
  exact (morseHessianMatrix_contDiffOn_ball hf).continuousOn.comp
    (continuous_id.smul continuous_const).continuousOn (fun _ ht => line_in_ball hx ht)

theorem morseTaylorMatrix_isSymm {f : V I → ℝ} {r : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball (0 : V I) r)) {x : V I} (hx : x ∈ ball (0 : V I) r) :
    (morseTaylorMatrix f x).IsSymm := by
  let L : Mat I →L[ℝ] Mat I := (Matrix.transposeLinearEquiv I I ℝ ℝ).toLinearMap.toContinuousLinearMap
  change L (morseTaylorMatrix f x) = _
  unfold morseTaylorMatrix
  rw [← L.intervalIntegral_comp_comm (morseTaylorIntegrand_intervalIntegrable hf hx)]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have hH := morseHessianMatrix_isSymm f (t • x)
    ((hf.contDiffAt (isOpen_ball.mem_nhds (line_in_ball hx ht'))).of_le (by simp))
  change ((1 - t) • morseHessianMatrix f (t • x))ᵀ = _
  rw [transpose_smul, hH.eq]

private def quadraticMatrixEvaluation (x : V I) : Mat I →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => x ⬝ᵥ (A *ᵥ x)
      map_add' := by intro A B; rw [add_mulVec, dotProduct_add]
      map_smul' := by intro t A; rw [smul_mulVec, dotProduct_smul]; rfl }

set_option maxHeartbeats 2300000 in
/-- At a critical point the integral Hessian is an exact quadratic
representation of the function's deviation from its critical value. -/
theorem morseTaylorMatrix_quadratic {f : V I → ℝ} {r : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball (0 : V I) r)) (hCrit : fderiv ℝ f 0 = 0)
    {x : V I} (hx : x ∈ ball (0 : V I) r) :
    f x = f 0 + x ⬝ᵥ (morseTaylorMatrix f x *ᵥ x) := by
  let L := quadraticMatrixEvaluation x
  obtain hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (x := (0 : V I)) (y := x)
    (f := f) (fun t ht => by
      rw [zero_add]
      exact (hf.contDiffAt (isOpen_ball.mem_nhds (line_in_ball hx ht))).of_le (by simp))
  simp only [zero_add, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply,
    hCrit, zero_apply, add_zero, pow_one, Nat.reduceAdd, iteratedFDeriv_two_apply] at hTaylor
  change f x = f 0 + L (morseTaylorMatrix f x)
  unfold morseTaylorMatrix
  rw [← L.intervalIntegral_comp_comm (morseTaylorIntegrand_intervalIntegrable hf hx)]
  refine hTaylor.trans (congrArg (f 0 + ·) ?_)
  apply intervalIntegral.integral_congr
  intro t _
  change (1 - t) • fderiv ℝ (fderiv ℝ f) (t • x) x x =
    L ((1 - t) • morseHessianMatrix f (t • x))
  rw [L.map_smul]
  exact congrArg ((1 - t) • ·) (morseHessianMatrix_pair f (t • x) x x).symm

theorem morseTaylorMatrix_zero (f : V I → ℝ) :
    morseTaylorMatrix f 0 = (2 : ℝ)⁻¹ • morseHessianMatrix f 0 := by
  simp only [morseTaylorMatrix, smul_zero, intervalIntegral.integral_smul_const]
  congr 1
  have h : IntervalIntegrable (fun x : ℝ => x) volume 0 1 := continuous_id.intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub intervalIntegrable_const h,
    intervalIntegral.integral_const, integral_id]
  norm_num

end

end Uniruledness.AbelianCover
