import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.PosDef
import Uniruledness.AbelianCover.HermitianDeterminantCurvature

/-!
# Smooth positive Hermitian determinant densities
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped ComplexOrder ContDiff Matrix

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive definite Hermitian matrix has positive real determinant density. -/
theorem positiveHermitianDeterminant_re_pos {H : Matrix I I ℂ} (hH : H.PosDef) : 0 < H.det.re := by
  let eig (i : I) := hH.isHermitian.eigenvalues i
  have hProd : ((∏ i, eig i : ℝ) : ℂ) = ∏ i, (eig i : ℂ) := map_prod Complex.ofRealHom _ _
  rw [hH.isHermitian.det_eq_prod_eigenvalues]
  change 0 < (∏ i, (eig i : ℂ)).re
  rw [← hProd, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ => hH.eigenvalues_pos i

/-- Entrywise regularity gives regularity of the determinant density. -/
theorem matrixDet_re_contDiffAt {H : E → Matrix I I ℂ} {x : E} {n : ℕ∞ω}
    (hH : ∀ i j, ContDiffAt ℝ n (fun y => H y i j) x) :
    ContDiffAt ℝ n (fun y => (H y).det.re) x := by
  have hDet : ContDiffAt ℝ n (fun y => (H y).det) x := by
    simp_rw [Matrix.det_apply']
    apply ContDiffAt.sum
    intro σ _
    exact contDiffAt_const.mul (contDiffAt_prod fun i _ => hH (σ i) i)
  exact Complex.reCLM.contDiff.contDiffAt.comp x hDet

theorem logPositiveHermitianDeterminant_contDiffAt {H : E → Matrix I I ℂ} {x : E} {n : ℕ∞ω}
    (hH : ∀ i j, ContDiffAt ℝ n (fun y => H y i j) x) (hP : (H x).PosDef) :
    ContDiffAt ℝ n (fun y => Real.log (H y).det.re) x :=
  (matrixDet_re_contDiffAt hH).log (positiveHermitianDeterminant_re_pos hP).ne'

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- The determinant curvature of a positive metric is invariant under a
holomorphic change of metric frame. -/
theorem positiveHermitianDeterminantCurvature_change {H A : E → Matrix I I ℂ} {x : E}
    (hH : ∀ i j, ContDiffAt ℝ 2 (fun y => H y i j) x) (hP : (H x).PosDef)
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x) (hInv : (A x).det ≠ 0) :
    extDeriv (complexPotentialOneForm (fun y => Real.log ((A y)ᴴ * H y * A y).det.re)) x =
      extDeriv (complexPotentialOneForm (fun y => Real.log (H y).det.re)) x :=
  hermitianDeterminantCurvature_change (matrixDet_re_contDiffAt hH) (positiveHermitianDeterminant_re_pos hP) hA hInv

end

end Uniruledness.AbelianCover
