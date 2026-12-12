import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Imaginary determinant curvature of a complex matrix connection
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped Matrix.Norms.Elementwise Topology

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private def imaginaryMatrixTrace (I : Type*) [Fintype I] [DecidableEq I] :
    Matrix I I ℂ →L[ℝ] ℝ := by
  letI : FiniteDimensional ℝ (Matrix I I ℂ) := Module.Finite.matrix
  exact Complex.imCLM.comp (Matrix.traceLinearMap I ℝ ℂ).toContinuousLinearMap

/-- The curvature matrix evaluated on two constant coordinate
vectors, including the commutator of the connection matrices. -/
def localComplexConnectionCurvature (A : E → E → Matrix I I ℂ) (x v w : E) : Matrix I I ℂ :=
  fderiv ℝ (fun y => A y w) x v - fderiv ℝ (fun y => A y v) x w +
    (A x v * A x w - A x w * A x v)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Twice the imaginary trace of the actual matrix curvature is the
exterior derivative of twice the imaginary trace of its connection.
The commutator drops out under the ordinary matrix trace. -/
theorem localComplexConnectionCurvature_imTrace (A : E → E → Matrix I I ℂ)
    (θ : E → E [⋀^Fin 1]→L[ℝ] ℝ) (x v w : E)
    (hθ : DifferentiableAt ℝ θ x)
    (hA : ∀ u, DifferentiableAt ℝ (fun y => A y u) x)
    (hTrace : ∀ᶠ y in 𝓝 x, ∀ u, θ y (fun _ => u) = 2 * (A y u).trace.im) :
    extDeriv θ x ![v, w] = 2 * (localComplexConnectionCurvature A x v w).trace.im := by
  let P := imaginaryMatrixTrace I
  have hEval (u z : E) :
      fderiv ℝ (fun y => θ y (fun _ => u)) x z = 2 * P (fderiv ℝ (fun y => A y u) x z) := by
    have hNear : (fun y => θ y (fun _ => u)) =ᶠ[𝓝 x] fun y => 2 * P (A y u) :=
      hTrace.mono (fun y hy => hy u)
    rw [hNear.fderiv_eq (𝕜 := ℝ)]
    have hDP : HasFDerivAt P P (A x u) := P.hasFDerivAt
    have hDA : HasFDerivAt (fun y => A y u) (fderiv ℝ (fun y => A y u) x) x :=
      (hA u).hasFDerivAt
    have hPC : HasFDerivAt (fun y => P (A y u)) (P.comp (fderiv ℝ (fun y => A y u) x)) x :=
      HasFDerivAt.comp (f := fun y : E => A y u)
        (g := (P : Matrix I I ℂ → ℝ)) x hDP hDA
    rw [(hPC.const_mul (2 : ℝ)).fderiv]
    rfl
  have hW : (0 : Fin 2).removeNth ![v, w] = fun _ => w := by
    funext j
    fin_cases j
    rfl
  have hV : (1 : Fin 2).removeNth ![v, w] = fun _ => v := by
    funext j
    fin_cases j
    rfl
  rw [extDeriv_apply hθ, Fin.sum_univ_two, hW, hV]
  change ((-1 : ℤ) ^ (0 : ℕ)) • (fderiv ℝ (fun y => θ y (fun _ => w)) x v) +
    ((-1 : ℤ) ^ (1 : ℕ)) • (fderiv ℝ (fun y => θ y (fun _ => v)) x w) = _
  rw [hEval w v, hEval v w]
  change ((-1 : ℤ) ^ (0 : ℕ)) • (2 * P (fderiv ℝ (fun y => A y w) x v)) +
    ((-1 : ℤ) ^ (1 : ℕ)) • (2 * P (fderiv ℝ (fun y => A y v) x w)) =
    2 * P (localComplexConnectionCurvature A x v w)
  have hComm : P (A x v * A x w - A x w * A x v) = 0 := by
    change ((A x v * A x w - A x w * A x v).trace).im = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm (A x v) (A x w), sub_self, Complex.zero_im]
  simp only [pow_zero, pow_one, one_smul, neg_smul, localComplexConnectionCurvature,
    map_add, map_sub, hComm, add_zero, mul_sub]
  ring

end

end Uniruledness.AbelianCover
