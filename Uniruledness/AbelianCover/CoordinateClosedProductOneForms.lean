import Uniruledness.AbelianCover.CoordinateTwoFormPoincare
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Closed one-forms in product coordinates
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Filter Set Metric
open scoped Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {θ : E × F → (E × F) →L[ℝ] ℝ} {p : E × F}

set_option backward.isDefEq.respectTransparency false in
/-- The differential of a twice continuously differentiable real function
is a closed one-form. -/
theorem coordinateDifferential_closed {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G → ℝ} {x : G} (hf : ContDiffAt ℝ 2 f x) :
    extDeriv (fun q => ofSubsingleton ℝ G ℝ (0 : Fin 1) (fderiv ℝ f q)) x = 0 := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hSym := hf.isSymmSndFDerivAt (by simp)
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
  rw [hw, extDeriv_covector_apply _ hD.hasFDerivAt]
  exact sub_eq_zero.mpr (hSym _ _)

private def restrictHorizontalCovector : ((E × F) →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E (E × F) ℝ).flip (ContinuousLinearMap.inl ℝ E F)

private theorem restrictHorizontalCovector_apply (f : (E × F) →L[ℝ] ℝ) :
    restrictHorizontalCovector f = f.comp (ContinuousLinearMap.inl ℝ E F) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The differential of the inclusion of a horizontal slice is the horizontal inclusion. -/
theorem coordinateHorizontalInsert_hasFDerivAt (x : E) (y : F) :
    HasFDerivAt (fun z => (z, y)) (ContinuousLinearMap.inl ℝ E F) x := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const y x)
  change HasFDerivAt (fun z => (z, y)) _ x at h
  exact h

private theorem closedProductOneForm_derivative_symmetric
    (hθ : DifferentiableAt ℝ θ p)
    (hClosed : extDeriv (fun q => ofSubsingleton ℝ (E × F) ℝ (0 : Fin 1) (θ q)) p = 0)
    (u v : E × F) :
    fderiv ℝ θ p u v = fderiv ℝ θ p v u := by
  have h := congrArg (fun f : (E × F) [⋀^Fin 2]→L[ℝ] ℝ => f ![u, v]) hClosed
  change extDeriv (fun q => ofSubsingleton ℝ (E × F) ℝ (0 : Fin 1) (θ q)) p ![u, v] = 0 at h
  rw [extDeriv_covector_apply θ hθ.hasFDerivAt] at h
  exact sub_eq_zero.mp h

set_option backward.isDefEq.respectTransparency false in
/-- The horizontal restriction of a closed one-form has symmetric
horizontal derivative at each fixed vertical parameter. -/
theorem closedProductOneForm_horizontalDerivative_symmetric
    (hθ : DifferentiableAt ℝ θ p)
    (hClosed : extDeriv (fun q => ofSubsingleton ℝ (E × F) ℝ (0 : Fin 1) (θ q)) p = 0)
    (u v : E) :
    fderiv ℝ (fun x => (θ (x, p.2)).comp (ContinuousLinearMap.inl ℝ E F)) p.1 u v =
      fderiv ℝ (fun x => (θ (x, p.2)).comp (ContinuousLinearMap.inl ℝ E F)) p.1 v u := by
  let L := restrictHorizontalCovector (E := E) (F := F)
  have h := L.hasFDerivAt.comp p.1 (hθ.hasFDerivAt.comp p.1 (coordinateHorizontalInsert_hasFDerivAt p.1 p.2))
  have hD : HasFDerivAt (fun x => (θ (x, p.2)).comp (ContinuousLinearMap.inl ℝ E F))
      (L.comp ((fderiv ℝ θ p).comp (ContinuousLinearMap.inl ℝ E F))) p.1 := by
    simpa only [L, Function.comp_def, restrictHorizontalCovector_apply] using h
  rw [hD.fderiv]
  exact closedProductOneForm_derivative_symmetric hθ hClosed (u, 0) (v, 0)

set_option backward.isDefEq.respectTransparency false in
/-- For a closed one-form with zero horizontal component near a point,
the vertical component has zero horizontal derivative there. -/
theorem closedProductOneForm_verticalDerivative_eq_zero
    (hθ : DifferentiableAt ℝ θ p)
    (hClosed : extDeriv (fun q => ofSubsingleton ℝ (E × F) ℝ (0 : Fin 1) (θ q)) p = 0)
    (hZero : ∀ᶠ q in 𝓝 p, ∀ u : E, θ q (u, 0) = 0) (v : F) :
    fderiv ℝ (fun x => θ (x, p.2) (0, v)) p.1 = 0 := by
  let L := ContinuousLinearMap.apply ℝ ℝ ((0, v) : E × F)
  have h := L.hasFDerivAt.comp p.1 (hθ.hasFDerivAt.comp p.1 (coordinateHorizontalInsert_hasFDerivAt p.1 p.2))
  have hD : HasFDerivAt (fun x => θ (x, p.2) (0, v))
      (L.comp ((fderiv ℝ θ p).comp (ContinuousLinearMap.inl ℝ E F))) p.1 := by
    simpa only [L, Function.comp_def, ContinuousLinearMap.apply_apply] using h
  rw [hD.fderiv]
  apply ContinuousLinearMap.ext
  intro u
  have hNear : (fun q => θ q (u, 0)) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := hZero.mono (fun _ hq => hq u)
  have hZ := (ContinuousLinearMap.apply ℝ ℝ ((u, 0) : E × F)).hasFDerivAt.comp p hθ.hasFDerivAt
  have hZ' : HasFDerivAt (fun q => θ q (u, 0)) _ p := hZ
  have hZeroD : fderiv ℝ (fun q => θ q (u, 0)) p = 0 :=
    (hNear.fderiv_eq (𝕜 := ℝ)).trans (fderiv_const_apply (0 : ℝ))
  have hEval := DFunLike.congr_fun (hZ'.fderiv.symm.trans hZeroD) (0, v)
  change fderiv ℝ θ p (0, v) (u, 0) = 0 at hEval
  exact (closedProductOneForm_derivative_symmetric hθ hClosed (u, 0) (0, v)).trans hEval

end

end Uniruledness.AbelianCover
