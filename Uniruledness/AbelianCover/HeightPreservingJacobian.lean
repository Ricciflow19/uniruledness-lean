import Uniruledness.AbelianCover.PositiveJacobianAtlas
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! For a height-preserving coordinate change, its Jacobian determinant
equals the Jacobian determinant of its restriction to a height slice. -/

namespace Uniruledness.AbelianCover

open Filter Function Module Set Topology
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A linear change preserving the first coordinate
has the same determinant as its restriction to the second space. -/
theorem det_eq_det_height_slice (D : (ℝ × E) →L[ℝ] ℝ × E)
    (h : ∀ z, (D z).1 = z.1) :
    D.toLinearMap.det =
      (((ContinuousLinearMap.snd ℝ ℝ E).comp D).comp (ContinuousLinearMap.inr ℝ ℝ E)).toLinearMap.det := by
  classical
  let b₀ := Module.Free.chooseBasis ℝ ℝ
  let b := Module.Free.chooseBasis ℝ E
  let T := (((ContinuousLinearMap.snd ℝ ℝ E).comp D).comp (ContinuousLinearMap.inr ℝ ℝ E)).toLinearMap
  let C := Matrix.of fun i j => b.repr (D (b₀ j, 0)).2 i
  have hM : LinearMap.toMatrix (b₀.prod b) (b₀.prod b) D.toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix b₀ b₀ LinearMap.id) 0 C (LinearMap.toMatrix b b T) := by
    ext i j
    cases i <;> cases j <;>
      simp [LinearMap.toMatrix_apply, Matrix.fromBlocks, C, T, h, Module.Basis.prod_apply, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  rw [← LinearMap.det_toMatrix (b₀.prod b), hM, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix, LinearMap.det_id, one_mul]

/-- In a height-preserving chart overlap, the height direction
contributes one to the Jacobian of the sliced coordinate change. -/
theorem det_fderiv_eq_det_fderiv_height_slice (G : ℝ × E → ℝ × E) (a : ℝ) (z : E)
    (hG : DifferentiableAt ℝ G (a, z))
    (hHeight : (fun x => (G x).1) =ᶠ[𝓝 (a, z)] Prod.fst) :
    (fderiv ℝ G (a, z)).toLinearMap.det =
      (fderiv ℝ (fun y => (G (a, y)).2) z).toLinearMap.det := by
  let D := fderiv ℝ G (a, z)
  let fst := ContinuousLinearMap.fst ℝ ℝ E
  let snd := ContinuousLinearMap.snd ℝ ℝ E
  let inr := ContinuousLinearMap.inr ℝ ℝ E
  have hDEq : fst.comp D = fst := by
    have h₁ := (fst.hasFDerivAt.comp (a, z) hG.hasFDerivAt).fderiv
    have h₂ := fst.hasFDerivAt (x := (a, z)) |>.fderiv
    exact h₁.symm.trans (hHeight.fderiv_eq.trans h₂)
  have hPres (v : ℝ × E) : (D v).1 = v.1 := DFunLike.congr_fun hDEq v
  have hIncl : HasFDerivAt (fun y : E => (a, y)) inr z := by
    convert inr.hasFDerivAt.const_add (a, (0 : E)) using 1
    ext y <;> simp [inr]
  have hSlice : HasFDerivAt (fun y => (G (a, y)).2) (snd.comp (D.comp inr)) z :=
    snd.hasFDerivAt.comp z (hG.hasFDerivAt.comp z hIncl)
  rw [hSlice.fderiv, det_eq_det_height_slice D hPres]
  rfl

end

end Uniruledness.AbelianCover
