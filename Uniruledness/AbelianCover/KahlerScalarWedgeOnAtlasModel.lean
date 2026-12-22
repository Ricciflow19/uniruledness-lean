import Uniruledness.AbelianCover.KahlerCanonicalMetricOnAtlas
import Uniruledness.AbelianCover.KahlerMetricScalarIntegral

/-!
# The scalar wedge identity in arbitrary complex chart models
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Filter Matrix
open scoped ComplexOrder ContDiff Matrix.Norms.Elementwise Topology

noncomputable section

variable {E I M J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [Fintype I] [DecidableEq I] [Nonempty I] [TopologicalSpace M]

private abbrev V := I → ℂ
private abbrev Form (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) :=
  X [⋀^Fin k]→L[ℝ] ℝ

variable {c : J → OpenPartialHomeomorph M E} {A : J → J → E → E →L[ℂ] E}

omit [CompleteSpace E] [DecidableEq I] [Nonempty I] in
private theorem form_compContinuousLinearMap_injective {k : ℕ}
    (e : V (I := I) ≃L[ℂ] E) :
    Function.Injective (fun (u : Form E k) =>
      u.compContinuousLinearMap (e.toContinuousLinearMap.restrictScalars ℝ)) := by
  intro u ψ h
  ext v
  have h' := congrArg (fun a : Form (V (I := I)) k => a (e.symm ∘ v)) h
  have hV : e ∘ e.symm ∘ v = v := by
    funext j
    exact e.apply_symm_apply _
  change u (e ∘ e.symm ∘ v) = ψ (e ∘ e.symm ∘ v) at h'
  rwa [hV] at h'

set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The determinant curvature and the Kähler form in the original
chart model satisfy the scalar wedge identity. -/
theorem exists_atlasKahlerScalarWedge (k : ℕ) (hDim : Fintype.card I = k + 1)
    (e : V (I := I) ≃L[ℂ] E) (η : closedChartTwoForms c A)
    (hJ : η ∈ realOneOneChartForms c A)
    (hp : ∀ j x, x ∈ (c j).target → PositiveOnComplexLines (η.val j x))
    (i : J) (x : E) (hx : x ∈ (c i).target) :
    ∃ S : ℝ, (k + 1) • coordinateWedgeTwo
      ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (atlasKahlerHermitianMatrix e η i) x)
      (coordinateTwoFormPower (η.val i x) k) =
      (S / 2) • coordinateTwoFormPower (η.val i x) (k + 1) := by
  let L := e.toContinuousLinearMap.restrictScalars ℝ
  let H := atlasKahlerHermitianMatrix e η i
  let z := e.symm x
  let α (v : V (I := I)) := kahlerFormInCoordinates e (η.val i (e v))
  have hZ : e z = x := e.apply_symm_apply _
  have hNear : ∀ᶠ v in 𝓝 z, e v ∈ (c i).target :=
    e.continuous.continuousAt.eventually ((c i).open_target.eventually_mem (hZ.symm ▸ hx))
  have hH (y : E) (hy : y ∈ (c i).target) : ContDiffAt ℝ 2 H y :=
    ((atlasKahlerHermitianMatrix_contDiffOn e η i).contDiffAt ((c i).open_target.mem_nhds hy)).of_le (by simp)
  have hE (v : V (I := I)) : ContDiffAt ℝ 2 e v := L.contDiff.contDiffAt
  have hDeriv (v : V (I := I)) : fderiv ℝ e v = L := L.hasFDerivAt.fderiv
  have hC := smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) i
  have hClosed (v : V (I := I)) (hv : e v ∈ (c i).target) :
      DifferentiableAt ℝ α v ∧ extDeriv α v = 0 := by
    have hd : DifferentiableAt ℝ (η.val i) (e v) :=
      (hC.contDiffAt ((c i).open_target.mem_nhds hv)).differentiableAt (by simp)
    have hA := extDeriv_pullback hd (hE v) (by simp)
    rw [show fderiv ℝ e = fun _ => L from funext hDeriv, closedChartTwoForms_closed η i (e v) hv] at hA
    let p : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (V (I := I) [⋀^Fin 2]→L[ℝ] ℝ) :=
      compContinuousLinearMapCLM L
    refine ⟨p.differentiableAt.comp v (hd.comp v L.differentiableAt), hA.trans ?_⟩
    ext w
    rfl
  obtain ⟨S, hW⟩ := exists_kahlerMetricCoordinateScalarWedge k hDim (H ∘ e) α z
    (hNear.mono fun v hv => (hH (e v) hv).comp v (hE v))
    (hNear.mono fun v hv => atlasKahlerHermitianMatrix_posDef e η hJ hp i (e v) hv)
    (hNear.mono hClosed)
    (hNear.mono fun v hv => hermitianMatrixFromKahlerForm_assoc (α v)
      (kahlerFormInCoordinates_invariant e _ (hJ i (e v) hv)))
  have hEntries (j k : I) : ContDiffAt ℝ 2 (fun y => H y j k) x := by
    exact ((contDiffAt_pi.mp ((contDiffAt_pi.mp (hH x hx)) j)) k)
  have hLog : ContDiffAt ℝ 2 (fun y => Real.log (H y).det.re) x :=
    logPositiveHermitianDeterminant_contDiffAt hEntries (atlasKahlerHermitianMatrix_posDef e η hJ hp i x hx)
  have hEan : AnalyticAt ℂ e z := e.toContinuousLinearMap.analyticAt z
  have hLog' : ContDiffAt ℝ 2 (fun y => Real.log (H y).det.re) (e z) := hZ ▸ hLog
  have hCurv := extDeriv_complexPotentialOneForm_comp_of_holomorphic hLog' hEan
  rw [hDeriv z, hZ] at hCurv
  refine ⟨S, form_compContinuousLinearMap_injective e ?_⟩
  let pull (r : ℕ) : Form E r →L[ℝ] Form (V (I := I)) r := compContinuousLinearMapCLM L
  let D := hermitianLogDeterminantCurvature H x
  let B := coordinateTwoFormPower (η.val i x) k
  let C := coordinateTwoFormPower (η.val i x) (k + 1)
  change pull _ ((k + 1) • coordinateWedgeTwo ((-1 / 2 : ℝ) • D) B) = pull _ ((S / 2) • C)
  rw [map_nsmul, map_smul]
  change (k + 1) • (coordinateWedgeTwo ((-1 / 2 : ℝ) • D) B).compContinuousLinearMap L =
    (S / 2) • C.compContinuousLinearMap L
  rw [← coordinateWedgeTwo_pullback]
  rw [show ((-1 / 2 : ℝ) • D).compContinuousLinearMap L =
    (-1 / 2 : ℝ) • D.compContinuousLinearMap L from map_smul (pull 2) _ _]
  unfold B C
  rw [← coordinateTwoFormPower_pullback, ← coordinateTwoFormPower_pullback]
  have hVal : α z = (η.val i x).compContinuousLinearMap L := by
    unfold α kahlerFormInCoordinates
    rw [hZ]
  change (k + 1) • coordinateWedgeTwo
      ((-1 / 2 : ℝ) • (extDeriv (complexPotentialOneForm (fun y => Real.log (H y).det.re)) x).compContinuousLinearMap L)
        (coordinateTwoFormPower ((η.val i x).compContinuousLinearMap L) k) =
      (S / 2) • coordinateTwoFormPower ((η.val i x).compContinuousLinearMap L) (k + 1)
  rw [← hVal, ← hCurv]
  exact hW

end

end Uniruledness.AbelianCover
