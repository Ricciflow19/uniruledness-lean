import Uniruledness.AbelianCover.KahlerMetricVolumeWedge
import Uniruledness.AbelianCover.NormalizationNormalFrameOrientation
import Uniruledness.AbelianCover.ToricProjectiveCurvatureCoordinates
import Uniruledness.AbelianCover.StandardHermitianRealBasis

/-!
# Positivity of Kähler volume in the integration basis
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators ComplexOrder InnerProductSpace

noncomputable section

private abbrev V := Fin 3 → ℂ

private def standardComplexCoordinateBasis : Module.Basis (Fin 3) ℂ V :=
  Pi.basisFun ℂ (Fin 3)

private def coordinatePlaneFrame (e : Module.Basis (Fin 3) ℂ V) (i : Fin 3) (a : Fin 2) : V :=
  if a = 0 then e i else Complex.I • e i

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem standardCoordinatePlaneFrame_eq :
    planeOrderedFrame (coordinatePlaneFrame standardComplexCoordinateBasis) =
      (rayZeroNormalRealBasis 0 toricProjectiveRealBasis : Fin 6 → V) := by
  let e := rayZeroNormalProductEquiv 0
  funext j
  apply e.injective
  have h (j : Fin 6) : e (rayZeroNormalRealBasis 0 toricProjectiveRealBasis j) =
      normalProductFrame toricProjectiveRealBasis j := by
    change e (e.symm (normalProductBasis toricProjectiveRealBasis j)) = _
    rw [e.apply_symm_apply]
    exact congrFun (normalProductBasis_coe _) j
  have hFrame : normalProductFrame toricProjectiveRealBasis =
      ![(0, 1), (0, Complex.I), (![1, 0], 0), (![Complex.I, 0], 0), (![0, 1], 0), (![0, Complex.I], 0)] := by
    rw [toricProjectiveRealBasis_coe]
    funext a
    fin_cases a <;> rfl
  rw [h, hFrame]
  have hs₀ : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  have hs₁ : (1 : Fin 2).succ = (2 : Fin 3) := rfl
  fin_cases j <;> apply Prod.ext <;>
    (first | funext a; fin_cases a | skip) <;>
    norm_num [e, rayZeroNormalProductEquiv, planeOrderedFrame, coordinatePlaneFrame,
      standardComplexCoordinateBasis, Pi.basisFun_apply, hs₀, hs₁]

/-- The standard complex coordinate order agrees with the orientation
used for the threefold curvature integrals. -/
theorem normalizationStandardHermitianRealBasis_eq_rayZero :
    ⇑(standardHermitianRealBasis (Equiv.refl (Fin 3))) = ⇑(rayZeroNormalRealBasis 0 toricProjectiveRealBasis) := by
  have hFrame : standardHermitianPlaneFrame (Equiv.refl (Fin 3)) =
      coordinatePlaneFrame standardComplexCoordinateBasis := by
    funext j a
    simp [standardHermitianPlaneFrame, coordinatePlaneFrame, standardComplexCoordinateBasis, Pi.basisFun_apply]
  exact (standardHermitianRealBasis_apply_eq_planeOrderedFrame (Equiv.refl (Fin 3))).trans
    ((congrArg planeOrderedFrame hFrame).trans standardCoordinatePlaneFrame_eq)

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every positive Hermitian metric gives positive Kähler volume in
the normalization's fixed real integration basis. -/
theorem normalizationKahlerVolumeCoordinate_pos (k : Fin 3)
    (H : Matrix (Fin 3) (Fin 3) ℂ) (η : V [⋀^Fin 2]→L[ℝ] ℝ) (hH : H.PosDef)
    (hAssoc : ∀ i j : Fin 3, ∀ a b : ℂ, η ![Pi.single i a, Pi.single j b] = (star a * H i j * b).im) :
    0 < coordinateTwoFormPower η 3 (rayZeroNormalRealBasis k toricProjectiveRealBasis) := by
  let Θ := coordinateTwoFormPower η 3
  let b₀ := rayZeroNormalRealBasis 0 toricProjectiveRealBasis
  let bₖ := rayZeroNormalRealBasis k toricProjectiveRealBasis
  have hK : Θ bₖ = Θ b₀ := by
    change Θ.toAlternatingMap bₖ = Θ.toAlternatingMap b₀
    have h := congrArg (fun f : V [⋀^Fin 6]→ₗ[ℝ] ℝ => f bₖ)
      (AlternatingMap.eq_smul_basis_det b₀ Θ.toAlternatingMap)
    change Θ.toAlternatingMap bₖ = Θ.toAlternatingMap b₀ • b₀.det bₖ at h
    rw [rayZeroNormalRealBasis_det, smul_eq_mul, mul_one] at h
    exact h
  change 0 < Θ bₖ
  rw [hK]
  have hEval := coordinateTwoFormPower_apply_of_plane_basis (E := V) (n := 3)
  have hDot := hermitianCoordinateTwoForm_apply H η hAssoc
  letI : NormedAddCommGroup V := H.toNormedAddCommGroup hH
  letI : SeminormedAddCommGroup V := H.toSeminormedAddCommGroup hH.posSemidef
  letI : InnerProductSpace ℂ V := H.toInnerProductSpace hH.posSemidef
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  let b := (stdOrthonormalBasis ℂ V).reindex (finCongr (by simp : Module.finrank ℂ V = 3))
  let B := kahlerRealOrthonormalFrame b
  have hHerm (u v : V) : η ![u, v] = (⟪u, v⟫_ℂ).im := by
    rw [hDot]
    change _ = ((H *ᵥ v) ⬝ᵥ star u).im
    rw [dotProduct_comm]
  have hZero (i : Fin 3) : B (i, 0) = b i := kahlerRealOrthonormalFrame_real b i
  have hOne (i : Fin 3) : B (i, 1) = Complex.I • b i := kahlerRealOrthonormalFrame_imag b i
  have hDiag (i : Fin 3) : η ![B (i, 0), B (i, 1)] = 1 := by
    rw [hHerm, hZero, hOne, inner_smul_right, b.inner_eq_ite]
    simp
  have hCross (u v : Fin 3 × Fin 2) (h : u.1 ≠ v.1) : η ![B u, B v] = 0 := by
    rcases u with ⟨i, p⟩
    rcases v with ⟨j, q⟩
    change i ≠ j at h
    fin_cases p <;> fin_cases q <;>
      simp [hHerm, hZero, hOne, b.inner_eq_ite, h, inner_smul_left, inner_smul_right]
  have hVal := hEval B.toBasis η hDiag hCross
  let L := standardComplexCoordinateBasis.equiv b.toBasis (Equiv.refl _)
  let A := L.restrictScalars ℝ
  have hL (i : Fin 3) : L (standardComplexCoordinateBasis i) = b i :=
    Module.Basis.equiv_apply _ _ _ _
  have hPlane (i : Fin 3) (a : Fin 2) :
      L (coordinatePlaneFrame standardComplexCoordinateBasis i a) = B (i, a) := by
    fin_cases a <;> simp [coordinatePlaneFrame, hL, hZero, hOne]
  have hFrame : planeOrderedFrame (fun i a => B (i, a)) = fun j => A (b₀ j) := by
    rw [← standardCoordinatePlaneFrame_eq]
    funext j
    fin_cases j <;> exact (hPlane _ _).symm
  have hDet : 0 < LinearMap.det A.toLinearMap := by
    change 0 < LinearMap.det (L.toLinearMap.restrictScalars ℝ)
    rw [LinearMap.det_restrictScalars, complex_algebraNorm_eq_normSq]
    exact Complex.normSq_pos.mpr L.isUnit_det'.ne_zero
  change Θ.toAlternatingMap (planeOrderedFrame (fun i a => B (i, a))) = _ at hVal
  rw [hFrame] at hVal
  have hPull :
      Θ.toAlternatingMap (fun j => A (b₀ j)) = Θ b₀ * LinearMap.det A.toLinearMap := by
    change Θ.toAlternatingMap (A.toLinearMap ∘ b₀) = _
    have h := congrArg (fun f : V [⋀^Fin 6]→ₗ[ℝ] ℝ => f (A.toLinearMap ∘ b₀))
      (AlternatingMap.eq_smul_basis_det b₀ Θ.toAlternatingMap)
    change Θ.toAlternatingMap (A.toLinearMap ∘ b₀) =
      Θ.toAlternatingMap b₀ • b₀.det (A.toLinearMap ∘ b₀) at h
    rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one, smul_eq_mul] at h
    exact h
  rw [hPull] at hVal
  apply pos_of_mul_pos_left _ hDet.le
  rw [hVal]
  positivity

end

end Uniruledness.AbelianCover
