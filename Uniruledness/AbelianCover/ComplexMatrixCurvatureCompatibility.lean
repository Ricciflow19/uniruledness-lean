import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.NoncommRing
import Uniruledness.AbelianCover.ComplexMatrixDifferential
import Uniruledness.AbelianCover.LocalComplexConnectionCurvature

/-!
# Curvature of a compatible matrix connection
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Mat" => Matrix I I ℂ

set_option backward.isDefEq.respectTransparency false in
/-- A locally metric-compatible matrix connection has skew-adjoint
curvature with respect to its metric matrix. -/
theorem localComplexConnectionCurvature_metric_skew
    (A : E → E → Mat) (H : E → Mat) (x u v : E)
    (hH : ContDiffAt ℝ 2 H x)
    (hA : ∀ w, DifferentiableAt ℝ (fun y => A y w) x)
    (hCompat : ∀ᶠ y in 𝓝 x, ∀ w,
      fderiv ℝ H y w = (A y w)ᴴ * H y + H y * A y w) :
    let R := localComplexConnectionCurvature A x u v
    Rᴴ * H x + H x * R = 0 := by
  let D (u v : E) := fderiv ℝ (fun y => A y v) x u
  let F (u v : E) := fderiv ℝ (fun y => fderiv ℝ H y v) x u
  have hDiff := hH.differentiableAt (by norm_num)
  have hF (u v : E) : F u v =
      (D u v)ᴴ * H x + (A x v)ᴴ * fderiv ℝ H x u +
        (fderiv ℝ H x u * A x v + H x * D u v) := by
    have hNear : (fun y => fderiv ℝ H y v) =ᶠ[𝓝 x]
        fun y => (A y v)ᴴ * H y + H y * A y v := hCompat.mono (fun _ hy => hy v)
    have hLeft := matrixDifferentiableAt_mul (matrixDifferentiableAt_adjoint (hA v)) hDiff
    have hRight := matrixDifferentiableAt_mul hDiff (hA v)
    unfold F D
    rw [hNear.fderiv_eq (𝕜 := ℝ), fderiv_fun_add hLeft hRight, add_apply,
      matrixFDeriv_mul_apply (matrixDifferentiableAt_adjoint (hA v)) hDiff,
      matrixFDeriv_mul_apply hDiff (hA v), matrixFDeriv_adjoint_apply (hA v)]
  have hEval (u v : E) : F u v = fderiv ℝ (fderiv ℝ H) x u v := by
    have hDiffD : DifferentiableAt ℝ (fderiv ℝ H) x :=
      (hH.fderiv_right (by norm_num)).differentiableAt_one
    let P : (E →L[ℝ] Mat) →L[ℝ] Mat := ContinuousLinearMap.apply ℝ Mat v
    have h := P.hasFDerivAt.comp x hDiffD.hasFDerivAt
    change HasFDerivAt (fun y => fderiv ℝ H y v) _ x at h
    unfold F
    rw [h.fderiv]
    rfl
  have hSymm : F u v = F v u := by
    rw [hEval, hEval]
    exact hH.isSymmSndFDerivAt (by simp) u v
  change (localComplexConnectionCurvature A x u v)ᴴ * H x + H x * localComplexConnectionCurvature A x u v = 0
  calc
    _ = F u v - F v u := by
      rw [hF u v, hF v u, hCompat.self_of_nhds u, hCompat.self_of_nhds v]
      unfold localComplexConnectionCurvature D
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
      noncomm_ring
    _ = 0 := sub_eq_zero.mpr hSymm

/-- A connection with zero torsion near the point satisfies the
first Bianchi identity on constant coordinate vectors. -/
theorem localComplexConnectionCurvature_bianchi
    (A : (I → ℂ) → (I → ℂ) → Mat) (x u v w : I → ℂ)
    (hA : ∀ z, DifferentiableAt ℝ (fun y => A y z) x)
    (hTorsion : ∀ᶠ y in 𝓝 x, ∀ p q, A y p *ᵥ q = A y q *ᵥ p) :
    localComplexConnectionCurvature A x u v *ᵥ w +
      localComplexConnectionCurvature A x v w *ᵥ u +
      localComplexConnectionCurvature A x w u *ᵥ v = 0 := by
  have hD (t p q : I → ℂ) :
      fderiv ℝ (fun y => A y p) x t *ᵥ q = fderiv ℝ (fun y => A y q) x t *ᵥ p := by
    have hEval : (fun y => A y p *ᵥ q) =ᶠ[𝓝 x] (fun y => A y q *ᵥ p) :=
      hTorsion.mono (fun _ hy => hy p q)
    rw [← matrixFDeriv_mulVec_apply q (hA p), ← matrixFDeriv_mulVec_apply p (hA q),
      hEval.fderiv_eq (𝕜 := ℝ)]
  have hT := hTorsion.self_of_nhds
  simp only [localComplexConnectionCurvature, Matrix.add_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec]
  rw [hD u w v, hD v w u, hD w v u, hT w v, hT w u, hT v u]
  abel

end

end Uniruledness.AbelianCover
