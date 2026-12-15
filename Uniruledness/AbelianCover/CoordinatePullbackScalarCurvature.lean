import Uniruledness.AbelianCover.CoordinateRicciTrace

/-! Invariance of scalar curvature under smooth coordinate changes. -/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ

set_option maxHeartbeats 1400000 in
/-- The Ricci tensor of a pullback metric is the pullback of the Ricci tensor. -/
theorem coordinateRicci_pullback (g : V J → Matrix J J ℝ) (f : V I → V J) (x : V I)
    (L : V I ≃L[ℝ] V J) (hL : HasFDerivAt f (L : V I →L[ℝ] V J) x)
    (hf : ContDiffAt ℝ 3 f x) (hg : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) (f x))
    (hG : IsUnit (g (f x)).det) (hSymm : ∀ᶠ y in 𝓝 (f x), ∀ a b, g y a b = g y b a) :
    let H := coordinateMetricPullback g f
    let A := coordinateJacobianMatrix f x
    ricciFromConnection (coordinateChristoffel H x) (connectionCoordinateDerivative (coordinateChristoffel H) x) =
      Aᵀ * ricciFromConnection (coordinateChristoffel g (f x))
        (connectionCoordinateDerivative (coordinateChristoffel g) (f x)) * A := by
  let H := coordinateMetricPullback g f
  let A := coordinateJacobianMatrix f x
  let e (i : I) : V I := Pi.single i 1
  let R := ricciFromConnection (coordinateChristoffel g (f x))
    (connectionCoordinateDerivative (coordinateChristoffel g) (f x))
  let S := ricciFromConnection (coordinateChristoffel H x) (connectionCoordinateDerivative (coordinateChristoffel H) x)
  change S = Aᵀ * R * A
  have hReg (a b : I) : ContDiffAt ℝ 2 (fun y => H y a b) x :=
    coordinateMetricPullback_contDiffAt g f x (by convert hf using 1; norm_num) hg a b
  have hH : IsUnit (H x).det := coordinateMetricPullback_isUnit_det g f x L hL hG
  have hΓg (a b c : J) : ContDiffAt ℝ 1 (fun y => coordinateChristoffel g y a b c) (f x) :=
    coordinateChristoffel_contDiffAt hg hG a b c
  have hΓH (a b c : I) : ContDiffAt ℝ 1 (fun y => coordinateChristoffel H y a b c) x :=
    coordinateChristoffel_contDiffAt hReg hH a b c
  have hSymmH : ∀ᶠ y in 𝓝 x, ∀ a b, H y a b = H y b a := by
    filter_upwards [hf.continuousAt.tendsto.eventually hSymm] with y hy a b
    change coordinateMetricPullback g f y a b = coordinateMetricPullback g f y b a
    rw [coordinateMetricPullback_apply, coordinateMetricPullback_apply]
    exact coordinateMetricPair_symm (g (f y)) hy _ _
  ext i j
  let T := coordinateRicciTraceMap H x (e i) (e j) hΓH
  let U := coordinateRicciTraceMap g (f x) (L (e i)) (L (e j)) hΓg
  have hInter : L.toLinearEquiv.toLinearMap.comp T = U.comp L.toLinearEquiv.toLinearMap := by
    apply (Pi.basisFun ℝ I).ext
    intro k
    have h := coordinateCurvatureEndomorphism_pullback_basis g f x L hL hf hg hG hSymm k j
    have hVec := congrArg (fun M : Matrix J I ℝ => M *ᵥ e i) h
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv, T, U, coordinateRicciTraceMap_apply]
    change L (coordinateCurvatureEndomorphism H x (e k) (e j) *ᵥ e i) =
      coordinateCurvatureEndomorphism g (f x) (L (e k)) (L (e j)) *ᵥ L (e i)
    simpa only [← Matrix.mulVec_mulVec, coordinateJacobianMatrix_mulVec,
      hL.fderiv, ContinuousLinearEquiv.coe_coe] using hVec
  have hConj : L.toLinearEquiv.conj T = U := by
    apply LinearMap.ext
    intro w
    have h := congrArg (fun F : V I →ₗ[ℝ] V J => F (L.symm w)) hInter
    change L (T (L.symm w)) = U w
    simpa only [LinearMap.comp_apply, ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using h
  have hTrace : LinearMap.trace ℝ (V J) U = LinearMap.trace ℝ (V I) T := by
    rw [← hConj]
    exact LinearMap.trace_conj' T L.toLinearEquiv
  have hS : LinearMap.trace ℝ (V I) T = S i j := by
    simpa only [T, S, e, single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using
      coordinateRicciTraceMap_trace H x (e i) (e j) hΓH hSymmH
  have hR : LinearMap.trace ℝ (V J) U = L (e i) ⬝ᵥ (R *ᵥ L (e j)) :=
    coordinateRicciTraceMap_trace g (f x) (L (e i)) (L (e j)) hΓg hSymm
  have hA := coordinateMetricPullback_apply (fun _ => R) f x i j
  change (Aᵀ * R * A) i j = _ at hA
  rw [hL.fderiv, ContinuousLinearEquiv.coe_coe] at hA
  exact hS.symm.trans (hTrace.symm.trans (hR.trans hA.symm))

private theorem trace_pullback_contraction (A : Matrix J I ℝ) (B : Matrix I J ℝ)
    (G R : Matrix J J ℝ) (hAB : A * B = 1) (hBA : B * A = 1)
    (hG : IsUnit G.det) (hH : IsUnit (Aᵀ * G * A).det) :
    ((Aᵀ * G * A)⁻¹ * (Aᵀ * R * A)).trace = (G⁻¹ * R).trace := by
  have hTB : Bᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, hAB, Matrix.transpose_one]
  have hLeft : (B * G⁻¹ * Bᵀ) * (Aᵀ * G * A) = 1 := by
    calc
      _ = B * (G⁻¹ * ((Bᵀ * Aᵀ) * (G * A))) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hTB, Matrix.one_mul, ← Matrix.mul_assoc G⁻¹, Matrix.nonsing_inv_mul _ hG, Matrix.one_mul, hBA]
  have hInv : (Aᵀ * G * A)⁻¹ = B * G⁻¹ * Bᵀ := by
    calc
      _ = ((B * G⁻¹ * Bᵀ) * (Aᵀ * G * A)) * (Aᵀ * G * A)⁻¹ := by rw [hLeft, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hH, Matrix.mul_one]
  have hProd : (B * G⁻¹ * Bᵀ) * (Aᵀ * R * A) = B * (G⁻¹ * R * A) := by
    calc
      _ = B * (G⁻¹ * ((Bᵀ * Aᵀ) * (R * A))) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTB, Matrix.one_mul, Matrix.mul_assoc]
  rw [hInv, hProd, Matrix.trace_mul_comm B, Matrix.mul_assoc, hAB, Matrix.mul_one]

/-- Scalar curvature is preserved by a smooth coordinate change with
invertible differential. -/
theorem coordinateScalarCurvature_pullback (g : V J → Matrix J J ℝ) (f : V I → V J) (x : V I)
    (L : V I ≃L[ℝ] V J) (hL : HasFDerivAt f (L : V I →L[ℝ] V J) x)
    (hf : ContDiffAt ℝ 3 f x) (hg : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) (f x))
    (hG : IsUnit (g (f x)).det) (hSymm : ∀ᶠ y in 𝓝 (f x), ∀ a b, g y a b = g y b a) :
    coordinateScalarCurvature (coordinateMetricPullback g f)
      (coordinateChristoffel (coordinateMetricPullback g f)) x =
      coordinateScalarCurvature g (coordinateChristoffel g) (f x) := by
  let A := coordinateJacobianMatrix f x
  let B := LinearMap.toMatrix' L.symm.toLinearEquiv.toLinearMap
  have hA : A = LinearMap.toMatrix' L.toLinearEquiv.toLinearMap := by
    unfold A coordinateJacobianMatrix
    rw [hL.fderiv]
    rfl
  have hAB : A * B = 1 := by
    rw [hA, ← LinearMap.toMatrix'_id, ← LinearMap.toMatrix'_comp]
    apply congrArg (LinearMap.toMatrix' : (V J →ₗ[ℝ] V J) → Matrix J J ℝ)
    apply LinearMap.ext
    intro w
    exact L.apply_symm_apply w
  have hBA : B * A = 1 := by
    rw [hA, ← LinearMap.toMatrix'_id, ← LinearMap.toMatrix'_comp]
    apply congrArg (LinearMap.toMatrix' : (V I →ₗ[ℝ] V I) → Matrix I I ℝ)
    apply LinearMap.ext
    intro w
    exact L.symm_apply_apply w
  have hRic := coordinateRicci_pullback g f x L hL hf hg hG hSymm
  have hH : IsUnit (Aᵀ * g (f x) * A).det := coordinateMetricPullback_isUnit_det g f x L hL hG
  unfold coordinateScalarCurvature
  rw [hRic]
  exact trace_pullback_contraction A B (g (f x)) _ hAB hBA hG hH

end

end Uniruledness.AbelianCover
