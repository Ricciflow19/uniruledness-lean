import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Differentiating matrix multiplication and conjugate transpose
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped ContDiff Matrix Matrix.Norms.Elementwise

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Mat" => Matrix I I ℂ

omit [DecidableEq I] in
private def matrixEntryCLM (i j : I) : Mat →L[ℝ] ℂ := by
  letI : FiniteDimensional ℝ Mat := Module.Finite.matrix
  exact ({ toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
    Mat →ₗ[ℝ] ℂ).toContinuousLinearMap

omit [DecidableEq I] in
/-- Differentiation commutes with taking a matrix entry. -/
theorem matrixFDeriv_entry_apply {A : E → Mat} {x v : E} (i j : I)
    (hA : DifferentiableAt ℝ A x) :
    fderiv ℝ (fun y => A y i j) x v = fderiv ℝ A x v i j := by
  let L : Mat →L[ℝ] ℂ := matrixEntryCLM i j
  have h := L.hasFDerivAt.comp x hA.hasFDerivAt
  change HasFDerivAt (fun y => A y i j) _ x at h
  rw [h.fderiv]
  rfl

omit [DecidableEq I] in
/-- Matrix entries inherit the differentiability of the matrix map. -/
theorem matrixEntry_differentiableAt {A : E → Mat} {x : E} (i j : I)
    (hA : DifferentiableAt ℝ A x) : DifferentiableAt ℝ (fun y => A y i j) x := by
  let L : Mat →L[ℝ] ℂ := matrixEntryCLM i j
  change DifferentiableAt ℝ (L ∘ A) x
  have h : DifferentiableAt ℝ (L : Mat → ℂ) (A x) := L.differentiableAt
  exact h.comp x hA

omit [DecidableEq I] in
/-- Matrix entries inherit the smoothness of the matrix map. -/
theorem matrixEntry_contDiffAt {A : E → Mat} {x : E} {n : ℕ∞ω} (i j : I)
    (hA : ContDiffAt ℝ n A x) : ContDiffAt ℝ n (fun y => A y i j) x := by
  let L : Mat →L[ℝ] ℂ := matrixEntryCLM i j
  change ContDiffAt ℝ n (L ∘ A) x
  have h : ContDiffAt ℝ n (L : Mat → ℂ) (A x) := L.contDiff.contDiffAt
  exact h.comp x hA

private def matrixMulCLM : Mat →L[ℝ] Mat →L[ℝ] Mat := by
  letI : FiniteDimensional ℝ Mat := Module.Finite.matrix
  let T : (Mat →ₗ[ℝ] Mat) ≃ₗ[ℝ] (Mat →L[ℝ] Mat) := LinearMap.toContinuousLinearMap
  exact (T.toLinearMap.comp (LinearMap.mul ℝ (A := Mat))).toContinuousLinearMap

private def matrixAdjointCLM : Mat →L[ℝ] Mat := by
  letI : FiniteDimensional ℝ Mat := Module.Finite.matrix
  exact ({ toFun := Matrix.conjTranspose
           map_add' := Matrix.conjTranspose_add
           map_smul' := fun r A => by simp [Matrix.conjTranspose_smul] } : Mat →ₗ[ℝ] Mat).toContinuousLinearMap

/-- Matrix multiplication preserves differentiability of the matrix fields. -/
theorem matrixDifferentiableAt_mul {A B : E → Mat} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    DifferentiableAt ℝ (fun y => A y * B y) x := by
  let L : Mat →L[ℝ] Mat →L[ℝ] Mat := matrixMulCLM
  have h : DifferentiableAt ℝ (fun y => L (A y)) x := L.differentiableAt.comp x hA
  exact h.clm_apply hB

/-- Conjugate transpose preserves real differentiability. -/
theorem matrixDifferentiableAt_adjoint {A : E → Mat} {x : E}
    (hA : DifferentiableAt ℝ A x) : DifferentiableAt ℝ (fun y => (A y)ᴴ) x := by
  let L : Mat →L[ℝ] Mat := matrixAdjointCLM
  change DifferentiableAt ℝ (L ∘ A) x
  have h : DifferentiableAt ℝ (L : Mat → Mat) (A x) := L.differentiableAt
  exact h.comp x hA

/-- The directional derivative satisfies the product rule for matrix multiplication. -/
theorem matrixFDeriv_mul_apply {A B : E → Mat} {x v : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    fderiv ℝ (fun y => A y * B y) x v = fderiv ℝ A x v * B x + A x * fderiv ℝ B x v := by
  let L : Mat →L[ℝ] Mat →L[ℝ] Mat := matrixMulCLM
  have hLA : HasFDerivAt (fun y => L (A y)) (L.comp (fderiv ℝ A x)) x :=
    L.hasFDerivAt.comp x hA.hasFDerivAt
  have h := hLA.clm_apply hB.hasFDerivAt
  change HasFDerivAt (fun y => A y * B y) _ x at h
  rw [h.fderiv]
  change A x * fderiv ℝ B x v + fderiv ℝ A x v * B x = _
  exact add_comm _ _

/-- Conjugate transpose is real-linear and commutes with differentiation. -/
theorem matrixFDeriv_adjoint_apply {A : E → Mat} {x v : E}
    (hA : DifferentiableAt ℝ A x) :
    fderiv ℝ (fun y => (A y)ᴴ) x v = (fderiv ℝ A x v)ᴴ := by
  let L : Mat →L[ℝ] Mat := matrixAdjointCLM
  have h := L.hasFDerivAt.comp x hA.hasFDerivAt
  change HasFDerivAt (fun y => (A y)ᴴ) _ x at h
  rw [h.fderiv]
  rfl

/-- Differentiation commutes with applying the matrix to a fixed vector. -/
theorem matrixFDeriv_mulVec_apply {A : E → Mat} {x v : E} (w : I → ℂ)
    (hA : DifferentiableAt ℝ A x) :
    fderiv ℝ (fun y => A y *ᵥ w) x v = fderiv ℝ A x v *ᵥ w := by
  letI : FiniteDimensional ℝ Mat := Module.Finite.matrix
  let L : Mat →L[ℝ] (I → ℂ) :=
    ({ toFun := fun X => X *ᵥ w
       map_add' := fun X Y => Matrix.add_mulVec X Y w
       map_smul' := fun a X => Matrix.smul_mulVec a X w } : Mat →ₗ[ℝ] (I → ℂ)).toContinuousLinearMap
  have h := L.hasFDerivAt.comp x hA.hasFDerivAt
  change HasFDerivAt (fun y => A y *ᵥ w) _ x at h
  rw [h.fderiv]
  rfl

end

end Uniruledness.AbelianCover
