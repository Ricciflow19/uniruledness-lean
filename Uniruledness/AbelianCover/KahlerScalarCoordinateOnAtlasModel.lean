import Uniruledness.AbelianCover.KahlerScalarTraceOnAtlasModel
import Uniruledness.AbelianCover.KahlerCoordinateScalarBridge

/-!
# The Kähler scalar in the native atlas equals coordinate scalar curvature
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Filter Matrix
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace Matrix.Norms.Elementwise Topology

noncomputable section

variable {E I M J L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [Fintype I] [DecidableEq I] [Nonempty I] [TopologicalSpace M] [Fintype L] [DecidableEq L]

private abbrev V := I → ℂ
private abbrev W := L → ℝ

variable {c : J → OpenPartialHomeomorph M E} {A : J → J → E → E →L[ℂ] E}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The scalar coefficient in the atlas Ricci wedge identity equals
the coordinate Levi–Civita scalar of the underlying real Hermitian
metric, in any real linear coordinate basis. -/
theorem atlasKahlerScalarWedge_eq_coordinateScalarCurvature (k : ℕ) (hDim : Fintype.card I = k + 1)
    (e : V (I := I) ≃L[ℂ] E) (D : W (L := L) ≃L[ℝ] V (I := I))
    (η : closedChartTwoForms c A)
    (hJ : η ∈ realOneOneChartForms c A)
    (hp : ∀ j x, x ∈ (c j).target → PositiveOnComplexLines (η.val j x))
    (i : J) (x : E) (hx : x ∈ (c i).target) (S : ℝ)
    (hS : (k + 1) • coordinateWedgeTwo
      ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (atlasKahlerHermitianMatrix e η i) x)
      (coordinateTwoFormPower (η.val i x) k) = (S / 2) • coordinateTwoFormPower (η.val i x) (k + 1)) :
    let H := atlasKahlerHermitianMatrix e η i ∘ e
    let z := e.symm x
    let g := kahlerRealCoordinateMetric D H
    S = coordinateScalarCurvature g (coordinateChristoffel g) (D.symm z) := by
  let L₀ := e.toContinuousLinearMap.restrictScalars ℝ
  let H := atlasKahlerHermitianMatrix e η i
  let z := e.symm x
  let α (v : V (I := I)) := kahlerFormInCoordinates e (η.val i (e v))
  have hZ : e z = x := e.apply_symm_apply _
  have hNear : ∀ᶠ v in 𝓝 z, e v ∈ (c i).target :=
    e.continuous.continuousAt.eventually ((c i).open_target.eventually_mem (hZ.symm ▸ hx))
  have hH (y : E) (hy : y ∈ (c i).target) : ContDiffAt ℝ 2 H y :=
    ((atlasKahlerHermitianMatrix_contDiffOn e η i).contDiffAt ((c i).open_target.mem_nhds hy)).of_le (by simp)
  have hE (v : V (I := I)) : ContDiffAt ℝ 2 e v := L₀.contDiff.contDiffAt
  have hDeriv (v : V (I := I)) : fderiv ℝ e v = L₀ := L₀.hasFDerivAt.fderiv
  have hC := smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) i
  have hClosed (v : V (I := I)) (hv : e v ∈ (c i).target) :
      DifferentiableAt ℝ α v ∧ extDeriv α v = 0 := by
    have hd : DifferentiableAt ℝ (η.val i) (e v) :=
      (hC.contDiffAt ((c i).open_target.mem_nhds hv)).differentiableAt (by simp)
    have hA := extDeriv_pullback hd (hE v) (by simp)
    rw [show fderiv ℝ e = fun _ => L₀ from funext hDeriv, closedChartTwoForms_closed η i (e v) hv] at hA
    let p : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (V (I := I) [⋀^Fin 2]→L[ℝ] ℝ) :=
      compContinuousLinearMapCLM L₀
    refine ⟨p.differentiableAt.comp v (hd.comp v L₀.differentiableAt), hA.trans ?_⟩
    ext w
    rfl
  have hPositive : ∀ᶠ v in 𝓝 z, (H (e v)).PosDef :=
    hNear.mono fun v hv => atlasKahlerHermitianMatrix_posDef e η hJ hp i (e v) hv
  have hScalar := kahlerCoordinateScalar_eq_realRicciTrace D (H ∘ e) α z
    (hNear.mono fun v hv => (hH (e v) hv).comp v (hE v)) hPositive
    (hNear.mono hClosed) (hNear.mono fun v hv => hermitianMatrixFromKahlerForm_assoc (α v)
      (kahlerFormInCoordinates_invariant e _ (hJ i (e v) hv)))
  obtain ⟨hP,hTrace⟩ := atlasKahlerScalarWedge_eq_realRicciTrace k hDim e η hJ hp i x hx S hS
  letI : NormedAddCommGroup (V (I := I)) := ((H ∘ e) z).toNormedAddCommGroup hP
  letI : SeminormedAddCommGroup (V (I := I)) := ((H ∘ e) z).toSeminormedAddCommGroup hP.posSemidef
  letI : InnerProductSpace ℂ (V (I := I)) := ((H ∘ e) z).toInnerProductSpace hP.posSemidef
  let b : OrthonormalBasis I ℂ (V (I := I)) :=
    (stdOrthonormalBasis ℂ (V (I := I))).reindex (Fintype.equivFinOfCardEq
      (show Fintype.card I = Module.finrank ℂ (V (I := I)) by simp)).symm
  exact (hTrace b).trans (hScalar b).symm

end

end Uniruledness.AbelianCover
