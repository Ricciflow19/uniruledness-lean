import Uniruledness.AbelianCover.RealNormalBlowupCoordinates
import Uniruledness.AbelianCover.ProjectiveBundleBlockJacobian

/-!
# Positive radial Jacobian in all even-pivot blow-up charts
-/

namespace Uniruledness.AbelianCover

open Function Set
open scoped ContDiff

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev C := ℝ × U
private abbrev B := ℝ × (U × U)

private def radialScale (p : C) : C := (p.1, p.1 • p.2)

private theorem radialScale_contDiff : ContDiff ℝ ∞ radialScale :=
  contDiff_fst.prodMk (contDiff_fst.smul contDiff_snd)

private theorem radialScale_det (p : C) :
    (fderiv ℝ radialScale p).toLinearMap.det = p.1 ^ 3 := by
  let A := ContinuousLinearMap.fst ℝ ℝ U
  let T := ContinuousLinearMap.snd ℝ ℝ U
  let B : C →L[ℝ] U := A.smulRight p.2 + p.1 • T
  have hB : HasFDerivAt (fun v : C => v.1 • v.2) B p := by
    have h := (A.hasFDerivAt (x := p)).smul (T.hasFDerivAt (x := p))
    have hEq : B = A p • T + A.smulRight (T p) := by
      change A.smulRight p.2 + p.1 • T = p.1 • T + A.smulRight p.2
      rw [add_comm]
    rw [hEq]
    exact h
  have hD : HasFDerivAt radialScale (A.prod B) p := A.hasFDerivAt.prodMk hB
  rw [hD.fderiv]
  have hJac := projectiveBundleBlockLinear_det (ContinuousLinearMap.id ℝ ℝ) B
  change (A.prod B).toLinearMap.det = _ at hJac
  rw [hJac]
  have hF : B.comp (ContinuousLinearMap.inr ℝ ℝ U) = p.1 • ContinuousLinearMap.id ℝ U := by
    apply ContinuousLinearMap.ext
    intro y
    change (0 : ℝ) • p.2 + p.1 • y = p.1 • y
    simp
  rw [hF]
  change (LinearMap.id : ℝ →ₗ[ℝ] ℝ).det * (p.1 • (LinearMap.id : U →ₗ[ℝ] U)).det = _
  rw [LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id, one_mul, mul_one]
  have hdim : Module.finrank ℝ U = 3 := by simp [Module.finrank_pi_fintype]
  rw [hdim]

private def swapBaseNormal : B ≃L[ℝ] U × C :=
  (show B ≃ₗ[ℝ] U × C from
    { toFun := fun w => (w.2.1, w.1, w.2.2)
      invFun := fun w => (w.2.1, w.1, w.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

/-- Reassemble the ordinary time, real, and imaginary reflection
coordinates after blowing down a selected projective ray. -/
def realNormalBlowupTimeSplit (i : Fin 4) (w : B) : B :=
  let n := (realProjectivePivotSplit 0).symm (w.1 • realProjectiveThreeLift i w.2.2)
  (n.1, w.2.1, n.2)

private theorem realNormalBlowupTimeSplit_eq (i : Fin 4) (w : B) :
    realNormalBlowupTimeSplit i w =
      swapBaseNormal.symm ((swapBaseNormal w).1, (realProjectivePivotSplit i).trans
        (realProjectivePivotSplit 0).symm (radialScale (swapBaseNormal w).2)) := by
  have h : w.1 • realProjectiveThreeLift i w.2.2 =
      realProjectivePivotSplit i (w.1, w.1 • w.2.2) := by
    rw [← realProjectivePivotSplit_lift, ← map_smul]
    congr 1
    exact Prod.ext (mul_one _) rfl
  unfold realNormalBlowupTimeSplit
  rw [h]
  rfl

theorem realNormalBlowupTimeSplit_contDiff (i : Fin 4) : ContDiff ℝ ∞ (realNormalBlowupTimeSplit i) := by
  let P := (realProjectivePivotSplit i).trans (realProjectivePivotSplit 0).symm
  have hEq : realNormalBlowupTimeSplit i =
      swapBaseNormal.symm ∘ (fun u : U × C => (u.1, P (radialScale u.2))) ∘ swapBaseNormal :=
    funext (realNormalBlowupTimeSplit_eq i)
  rw [hEq]
  exact swapBaseNormal.symm.contDiff.comp
    ((contDiff_fst.prodMk (P.contDiff.comp (radialScale_contDiff.comp contDiff_snd))).comp swapBaseNormal.contDiff)

set_option maxHeartbeats 12000000 in
/-- Blowing down with any of the even homogeneous pivots has determinant
exactly the cube of the radial coordinate in the ordinary split model. -/
theorem realNormalBlowupTimeSplit_det (i : Fin 4) (w : B) :
    (fderiv ℝ (realNormalBlowupTimeSplit i) w).toLinearMap.det = w.1 ^ 3 := by
  let P := (realProjectivePivotSplit i).trans (realProjectivePivotSplit 0).symm
  let u := swapBaseNormal w
  let T (v : U × C) := (v.1, P (radialScale v.2))
  have hP : P.toLinearMap.det = 1 := by
    have h := realProjectiveThreeSplitLinearMap_det i 0 (ContinuousLinearMap.id ℝ V)
    change P.toLinearMap.det = (LinearMap.id : V →ₗ[ℝ] V).det at h
    simpa using h
  let D := P.toContinuousLinearMap.comp (fderiv ℝ radialScale u.2)
  have hDer : HasFDerivAt T ((ContinuousLinearMap.id ℝ U).prodMap D) u := by
    have hF : HasFDerivAt (fun v : U × C => P (radialScale v.2))
        (D.comp (ContinuousLinearMap.snd ℝ U C)) u :=
      (P.hasFDerivAt.comp u.2 ((radialScale_contDiff.differentiable (by simp) u.2).hasFDerivAt)).comp u
        (ContinuousLinearMap.snd ℝ U C).hasFDerivAt
    exact (ContinuousLinearMap.fst ℝ U C).hasFDerivAt.prodMk hF
  have hD := (swapBaseNormal.symm.hasFDerivAt.comp w (hDer.comp w swapBaseNormal.hasFDerivAt)).fderiv
  have hEq : realNormalBlowupTimeSplit i = swapBaseNormal.symm ∘ T ∘ swapBaseNormal :=
    funext (realNormalBlowupTimeSplit_eq i)
  rw [hEq]
  change fderiv ℝ (fun v => swapBaseNormal.symm (T (swapBaseNormal v))) w = _ at hD
  change (fderiv ℝ (fun v => swapBaseNormal.symm (T (swapBaseNormal v))) w).toLinearMap.det = _
  rw [hD]
  change (swapBaseNormal.symm.toLinearMap.comp
    (((ContinuousLinearMap.id ℝ U).prodMap D).toLinearMap.comp swapBaseNormal.toLinearMap)).det = _
  rw [show (swapBaseNormal.symm.toLinearMap.comp
    (((ContinuousLinearMap.id ℝ U).prodMap D).toLinearMap.comp swapBaseNormal.toLinearMap)).det =
      ((ContinuousLinearMap.id ℝ U).prodMap D).toLinearMap.det from
        LinearMap.det_conj _ swapBaseNormal.symm.toLinearEquiv]
  change ((LinearMap.id : U →ₗ[ℝ] U).prodMap D.toLinearMap).det = _
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  change (P.toLinearMap.comp (fderiv ℝ radialScale u.2).toLinearMap).det = _
  rw [LinearMap.det_comp, hP, one_mul, radialScale_det]
  rfl

end

end Uniruledness.AbelianCover
