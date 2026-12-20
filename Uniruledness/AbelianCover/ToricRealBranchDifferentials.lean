import Uniruledness.AbelianCover.ToricRealBranchProjectiveMap
import Uniruledness.AbelianCover.NormalizationConjugationAnalytic
import Uniruledness.AbelianCover.ExplicitBranchAnalyticCoordinates

/-!
# Transverse real branch differentials on the toric base
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology Uniruledness.AppendixA
open scoped ContDiff Topology

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 3 → ℂ
private abbrev P (i : MaximalChart) (b : Fin 4) (z : V) :=
  MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b)

private theorem complexRealPart_average (v : V) :
    realToricCoordinateInclusion (realToricCoordinateProjection v) = (2 : ℝ)⁻¹ • (v + complexCoordinateConjugation v) := by
  funext k
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring

set_option maxHeartbeats 4500000 in
/-- The complex differential of a real branch polynomial at a real
point intertwines ordinary complex conjugation. -/
theorem realToricBranchComplexDerivative_conj (i : MaximalChart) (b : Fin 4) (z : U) (w : V) :
    fderiv ℂ (P i b) (realToricCoordinateInclusion z) (complexCoordinateConjugation w) =
      starRingEnd ℂ (fderiv ℂ (P i b) (realToricCoordinateInclusion z) w) := by
  let x := realToricCoordinateInclusion z
  let D := fderiv ℂ (P i b) x
  let C := (complexCoordinateConjugationL (Fin 3)).toContinuousLinearMap
  let K := Complex.conjCLE.toContinuousLinearMap
  have hX : C x = x := by
    funext k
    simp [C, x]
  have hD : HasFDerivAt (P i b) (D.restrictScalars ℝ) x :=
    ((complexPolynomial_analyticAt (hBranchPolynomialSection ℂ i b) x).differentiableAt.hasFDerivAt).restrictScalars ℝ
  have hDC : HasFDerivAt (P i b ∘ C) ((D.restrictScalars ℝ).comp C) x :=
    (hX.symm ▸ hD).comp x C.hasFDerivAt
  have hKD : HasFDerivAt (K ∘ P i b) (K.comp (D.restrictScalars ℝ)) x := K.hasFDerivAt.comp x hD
  have hComp : P i b ∘ C = K ∘ P i b := by
    funext v
    exact hBranchPolynomialSection_conjugation i v b
  have hLin : (D.restrictScalars ℝ).comp C = K.comp (D.restrictScalars ℝ) := by
    rw [hComp] at hDC
    exact hDC.unique hKD
  exact DFunLike.congr_fun hLin w

/-- Real directional derivatives can be read off by taking the real part
of any complex tangent direction, because the branch polynomials are real. -/
theorem realToricBranchVector_fderiv_projection (i : MaximalChart) (b : Fin 4) (z : U) (v : V) :
    fderiv ℝ (fun w => realToricBranchVector i w b) z (realToricCoordinateProjection v) =
      (fderiv ℂ (P i b) (realToricCoordinateInclusion z) v).re := by
  let x := realToricCoordinateInclusion z
  let D := fderiv ℂ (P i b) x
  have hD : HasFDerivAt (P i b) (D.restrictScalars ℝ) x :=
    ((complexPolynomial_analyticAt (hBranchPolynomialSection ℂ i b) x).differentiableAt.hasFDerivAt).restrictScalars ℝ
  have h := Complex.reCLM.hasFDerivAt.comp z (hD.comp z realToricCoordinateInclusion.hasFDerivAt)
  change HasFDerivAt (fun w => realToricBranchVector i w b)
    (Complex.reCLM.comp ((D.restrictScalars ℝ).comp realToricCoordinateInclusion)) z at h
  rw [h.fderiv]
  change (D (realToricCoordinateInclusion (realToricCoordinateProjection v))).re = (D v).re
  rw [complexRealPart_average]
  change ((D.restrictScalars ℝ) ((2 : ℝ)⁻¹ • (v + complexCoordinateConjugation v))).re = _
  rw [map_smul]
  change (((2 : ℝ)⁻¹) • D (v + complexCoordinateConjugation v)).re = _
  have hConj : D (complexCoordinateConjugation v) = starRingEnd ℂ (D v) :=
    realToricBranchComplexDerivative_conj i b z v
  rw [map_add, hConj]
  simp
  ring

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9500000 in
/-- For any ordering of the four sections, the real derivatives of the
vanishing numerator sections can independently prescribe arbitrary real values. -/
theorem realToricBranchVector_active_differentials_surjective (i : MaximalChart) (z : U)
    (π : Equiv.Perm (Fin 4)) (target : Fin 3 → ℝ) :
    ∃ v : U, ∀ j : Fin 3, realToricBranchVector i z (π j.castSucc) = 0 →
      fderiv ℝ (fun w => realToricBranchVector i w (π j.castSucc)) z v = target j := by
  let x := realToricCoordinateInclusion z
  obtain ⟨B, r, e, hB, hr, hx, hE, hAna, hInv⟩ :=
    hBranchPolynomialSections_has_analyticCoordinates_with_inverse_for_permutation i x π
  have hNear : e ∘ e.symm =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.eventually_mem (e.map_source hx)] with v hv
    exact e.right_inv hv
  have hD := hAna.differentiableAt.hasFDerivAt
  have hI := hInv.differentiableAt.hasFDerivAt
  have hChain : (fderiv ℂ e x).comp (fderiv ℂ e.symm (e x)) = ContinuousLinearMap.id ℂ V := by
    have hInvx := e.left_inv hx
    have hD' : HasFDerivAt e (fderiv ℂ e x) (e.symm (e x)) := hInvx.symm ▸ hD
    rw [← (hD'.comp (e x) hI).fderiv, hNear.fderiv_eq (𝕜 := ℂ), fderiv_id]
  let w := fderiv ℂ e.symm (e x) (realToricCoordinateInclusion target)
  have hW : fderiv ℂ e x w = realToricCoordinateInclusion target :=
    DFunLike.congr_fun hChain (realToricCoordinateInclusion target)
  refine ⟨realToricCoordinateProjection w, fun j hj => ?_⟩
  have hZero : P i (π j.castSucc) x = 0 := by
    have h := realToricBranchVector_complexify i z (π j.castSucc)
    rw [hj, Complex.ofReal_zero] at h
    exact h.symm
  have hJ : j ∈ B := (hB j).mpr hZero
  let L : V →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have hRow : (fun y => e y j) = P i (π j.castSucc) := by
    funext y
    rw [congrFun (congrFun hE y) j, hr j hJ]
  have hF : HasFDerivAt (P i (π j.castSucc)) (L.comp (fderiv ℂ e x)) x := by
    rw [← hRow]
    exact L.hasFDerivAt.comp x hD
  have hEval : fderiv ℂ (P i (π j.castSucc)) x w = (target j : ℂ) := by
    rw [hF.fderiv]
    change fderiv ℂ e x w j = _
    rw [hW]
    rfl
  rw [realToricBranchVector_fderiv_projection, hEval]
  exact Complex.ofReal_re _

end

end Uniruledness.AbelianCover
