import Uniruledness.AbelianCover.MorseTaylorMatrix
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.MeasureTheory.Function.Jacobian

/-! Sard's lemma for the coordinate differential gives arbitrarily
small linear perturbations with only nondegenerate critical points
on an open Euclidean chart. -/

namespace Uniruledness.AbelianCover

open Filter Matrix MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

private abbrev V (d : ℕ) := Fin d → ℝ

private def differentialCoordinates (d : ℕ) : (V d →L[ℝ] ℝ) →L[ℝ] V d :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)

private def linearHeight {d : ℕ} (a : V d) : V d →L[ℝ] ℝ :=
  (dotProductEquiv ℝ (Fin d) a).toContinuousLinearMap

private theorem differentialCoordinates_linearHeight {d : ℕ} (a : V d) :
    differentialCoordinates d (linearHeight a) = a := by
  funext i
  exact dotProduct_single_one a i

private theorem determinant_differentialCoordinates_comp {d : ℕ} (f : V d → ℝ) (x : V d) :
    ((differentialCoordinates d).comp (fderiv ℝ (fderiv ℝ f) x)).det =
      (morseHessianMatrix f x).det := by
  let L := (differentialCoordinates d).comp (fderiv ℝ (fderiv ℝ f) x)
  have hMat : LinearMap.toMatrix' L.toLinearMap = (morseHessianMatrix f x)ᵀ := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    rfl
  exact (LinearMap.det_toMatrix' L.toLinearMap).symm.trans
    ((congrArg Matrix.det hMat).trans (Matrix.det_transpose _))

private theorem morseHessianMatrix_sub_linearHeight {d : ℕ} {f : V d → ℝ}
    {U : Set (V d)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (x : V d) (hx : x ∈ U) (a : V d) :
    morseHessianMatrix (fun y => f y - linearHeight a y) x = morseHessianMatrix f x := by
  have hFirst : fderiv ℝ (fun y => f y - linearHeight a y) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f y - linearHeight a := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hD := (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
    rw [fderiv_fun_sub hD (linearHeight a).differentiableAt, ContinuousLinearMap.fderiv]
  have hSecond : fderiv ℝ (fderiv ℝ (fun y => f y - linearHeight a y)) x =
      fderiv ℝ (fderiv ℝ f) x := by
    rw [hFirst.fderiv_eq, fderiv_sub_const]
  unfold morseHessianMatrix
  rw [hSecond]

/-- Every positive coefficient bound permits a linear perturbation
whose critical points on the open chart have invertible Hessians. -/
theorem exists_small_linear_perturbation_nondegenerate_critical_points
    {d : ℕ} {f : V d → ℝ} {U : Set (V d)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ ball (0 : V d) ε, ∀ x ∈ U,
      fderiv ℝ (fun y => f y - a ⬝ᵥ y) x = 0 →
      IsUnit (morseHessianMatrix (fun y => f y - a ⬝ᵥ y) x).det := by
  let A := differentialCoordinates d
  let g := A ∘ fderiv ℝ f
  let S := {x ∈ U | (morseHessianMatrix f x).det = 0}
  let D (x : V d) := A.comp (fderiv ℝ (fderiv ℝ f) x)
  have hD₁ := hf.fderiv_of_isOpen (m := 1) hU (by norm_num)
  have hD (x : V d) (hx : x ∈ S) : HasFDerivWithinAt g (D x) S x := by
    have hDiff := (hD₁.contDiffAt (hU.mem_nhds hx.1)).differentiableAt (by norm_num)
    exact (A.hasFDerivAt.comp x hDiff.hasFDerivAt).hasFDerivWithinAt
  have hZero : volume (g '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume hD
    intro x hx
    exact (determinant_differentialCoordinates_comp f x).trans hx.2
  have hExists : ∃ a ∈ ball (0 : V d) ε, a ∉ g '' S := by
    by_contra! h
    have hPos : 0 < volume (ball (0 : V d) ε) :=
      isOpen_ball.measure_pos volume ⟨0, mem_ball_self hε⟩
    exact hPos.not_ge (hZero ▸ measure_mono h)
  obtain ⟨a, ha, hAvoid⟩ := hExists
  refine ⟨a, ha, fun x hx hc => ?_⟩
  change fderiv ℝ (fun y => f y - linearHeight a y) x = 0 at hc
  change IsUnit (morseHessianMatrix (fun y => f y - linearHeight a y) x).det
  rw [morseHessianMatrix_sub_linearHeight hU hf x hx]
  apply isUnit_iff_ne_zero.mpr
  intro hdet
  apply hAvoid
  refine ⟨x, ⟨hx, hdet⟩, ?_⟩
  have hF := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  rw [fderiv_fun_sub hF (linearHeight a).differentiableAt, ContinuousLinearMap.fderiv, sub_eq_zero] at hc
  exact (congrArg A hc).trans (differentialCoordinates_linearHeight a)

end

end Uniruledness.AbelianCover
