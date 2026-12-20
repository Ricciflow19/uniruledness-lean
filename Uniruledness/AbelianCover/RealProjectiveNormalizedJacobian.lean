import Uniruledness.AbelianCover.HeightPreservingJacobian
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Determinant

/-!
# Jacobian of normalized affine real projective coordinates

In dimension four the denominator of the projective Jacobian is the
fourth power of the nonzero homogeneous pivot. This makes the
projective-fiber orientation sign equal to the linear orientation sign.
-/

namespace Uniruledness.AbelianCover

open Filter Set Function Module Topology
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev V (E : Type*) := ℝ × E

/-- The affine coordinate map of a linear transformation in normalized
unit-pivot coordinates. -/
def normalizedRealProjectiveMap (L : V E →L[ℝ] V E) (x : E) : E :=
  (L (1, x)).1⁻¹ • (L (1, x)).2

theorem normalizedRealProjectiveMap_contDiffAt (L : V E →L[ℝ] V E) (x : E)
    (h : (L (1, x)).1 ≠ 0) : ContDiffAt ℝ ∞ (normalizedRealProjectiveMap L) x := by
  have hPair : ContDiff ℝ ∞ (fun z : E => L (1, z)) := L.contDiff.comp (contDiff_const.prodMk contDiff_id)
  exact ((contDiff_fst.comp hPair).contDiffAt.inv h).smul (contDiff_snd.comp hPair).contDiffAt

private def projectiveShear (z : E) : V E →L[ℝ] V E :=
  (ContinuousLinearMap.fst ℝ ℝ E).prod
    (ContinuousLinearMap.snd ℝ ℝ E + (ContinuousLinearMap.fst ℝ ℝ E).smulRight z)

private theorem projectiveShear_apply (z : E) (v : V E) :
    projectiveShear z v = (v.1, v.2 + v.1 • z) := rfl

private theorem projectiveShear_det (z : E) : (projectiveShear z).toLinearMap.det = 1 := by
  rw [det_eq_det_height_slice _ (fun v => rfl)]
  have h : (((ContinuousLinearMap.snd ℝ ℝ E).comp (projectiveShear z)).comp
      (ContinuousLinearMap.inr ℝ ℝ E)).toLinearMap = LinearMap.id := by
    ext v
    change v + (0 : ℝ) • z = v
    simp
  rw [h, LinearMap.det_id]

/-- A linear map with invariant first coordinate line has the determinant
factorization of an upper block triangular matrix. -/
private theorem det_invariant_first_line (D : V E →L[ℝ] V E) (a : ℝ)
    (h : ∀ t : ℝ, D (t, 0) = (a * t, 0)) :
    D.toLinearMap.det = a *
      (((ContinuousLinearMap.snd ℝ ℝ E).comp D).comp (ContinuousLinearMap.inr ℝ ℝ E)).toLinearMap.det := by
  classical
  let b₀ := Module.Free.chooseBasis ℝ ℝ
  let b := Module.Free.chooseBasis ℝ E
  let T := (((ContinuousLinearMap.snd ℝ ℝ E).comp D).comp (ContinuousLinearMap.inr ℝ ℝ E)).toLinearMap
  let A : ℝ →ₗ[ℝ] ℝ := a • LinearMap.id
  let C := Matrix.of fun i j => b₀.repr (D (0, b j)).1 i
  have hM : LinearMap.toMatrix (b₀.prod b) (b₀.prod b) D.toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix b₀ b₀ A) C 0 (LinearMap.toMatrix b b T) := by
    ext i j
    cases i <;> cases j <;>
      simp [LinearMap.toMatrix_apply, Matrix.fromBlocks, C, T, A, h, Module.Basis.prod_apply,
        Finsupp.single_apply, eq_comm, smul_eq_mul]
    rename_i i j
    change a * (1 : Matrix (Module.Free.ChooseBasisIndex ℝ ℝ) (Module.Free.ChooseBasisIndex ℝ ℝ) ℝ) i j =
      (b₀.repr (a • b₀ j)) i
    rw [map_smul]
    simp [Matrix.one_apply, Finsupp.single_apply, smul_eq_mul, eq_comm]
  rw [← LinearMap.det_toMatrix (b₀.prod b), hM, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]
  have hd : A.det = a := by
    rw [show A = a • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) from rfl, LinearMap.det_smul,
      LinearMap.det_id, Module.finrank_self]
    simp
  rw [hd]

set_option maxHeartbeats 10000000 in
/-- The exact homogeneous-pivot Jacobian identity, with denominator
power one plus the affine dimension. -/
theorem normalizedRealProjectiveMap_jacobian (L : V E →L[ℝ] V E) (x : E)
    (h : (L (1, x)).1 ≠ 0) :
    L.toLinearMap.det = (L (1, x)).1 ^ (Module.finrank ℝ E + 1) *
      (fderiv ℝ (normalizedRealProjectiveMap L) x).toLinearMap.det := by
  let a := (L (1, x)).1
  let b := normalizedRealProjectiveMap L x
  let D := fderiv ℝ (normalizedRealProjectiveMap L) x
  let A := ((ContinuousLinearMap.fst ℝ ℝ E).comp L).comp (ContinuousLinearMap.inr ℝ ℝ E)
  let B := ((ContinuousLinearMap.snd ℝ ℝ E).comp L).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hIncl : HasFDerivAt (fun y : E => ((1 : ℝ), y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasFDerivAt_const (c := (1 : ℝ)) x).prodMk (hasFDerivAt_id x)
  have hA : HasFDerivAt (fun y : E => (L (1, y)).1) A x :=
    ((ContinuousLinearMap.fst ℝ ℝ E).comp L).hasFDerivAt.comp x hIncl
  have hB : HasFDerivAt (fun y : E => (L (1, y)).2) B x :=
    ((ContinuousLinearMap.snd ℝ ℝ E).comp L).hasFDerivAt.comp x hIncl
  have hD : HasFDerivAt (normalizedRealProjectiveMap L) D x :=
    ((normalizedRealProjectiveMap_contDiffAt L x h).differentiableAt (by simp)).hasFDerivAt
  have hNear : ∀ᶠ y in 𝓝 x, (L (1, y)).1 ≠ 0 :=
    hA.continuousAt.eventually (isOpen_compl_singleton.eventually_mem h)
  have hEq : (fun y : E => (L (1, y)).1 • normalizedRealProjectiveMap L y) =ᶠ[𝓝 x]
      (fun y : E => (L (1, y)).2) := by
    filter_upwards [hNear] with y hy
    rw [normalizedRealProjectiveMap, smul_smul, mul_inv_cancel₀ hy, one_smul]
  have hProduct := hA.smul hD
  have hProduct' := hProduct.congr_of_eventuallyEq hEq.symm
  have hLin := hProduct'.unique hB
  have hDB (v : E) : a • D v + A v • b = B v := by
    have hx := DFunLike.congr_fun hLin v
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply] using hx
  have hNorm : a • b = (L (1, x)).2 := by
    change a • (a⁻¹ • (L (1, x)).2) = _
    rw [smul_smul, mul_inv_cancel₀ h, one_smul]
  let K := (projectiveShear (-b)).comp (L.comp (projectiveShear x))
  have hFirst (t : ℝ) : K (t, 0) = (a * t, 0) := by
    change projectiveShear (-b) (L (projectiveShear x (t, 0))) = _
    rw [projectiveShear_apply, projectiveShear_apply, zero_add]
    have he : (t, t • x) = t • ((1 : ℝ), x) := Prod.ext (by simp) rfl
    rw [he, map_smul]
    apply Prod.ext
    · change t * a = a * t
      ring
    · change t • (L (1, x)).2 + (t * a) • -b = 0
      rw [← hNorm, smul_smul, smul_neg, add_neg_cancel]
  have hVert : (((ContinuousLinearMap.snd ℝ ℝ E).comp K).comp
      (ContinuousLinearMap.inr ℝ ℝ E)).toLinearMap = a • D.toLinearMap := by
    ext v
    change (projectiveShear (-b) (L (projectiveShear x (0, v)))).2 = a • D v
    rw [projectiveShear_apply, projectiveShear_apply, zero_smul, add_zero]
    change B v + A v • -b = a • D v
    rw [← hDB v, smul_neg, add_neg_cancel_right]
  have hDet : K.toLinearMap.det = L.toLinearMap.det := by
    change ((projectiveShear (-b)).toLinearMap.comp
      (L.toLinearMap.comp (projectiveShear x).toLinearMap)).det = _
    rw [LinearMap.det_comp, LinearMap.det_comp, projectiveShear_det, projectiveShear_det, one_mul, mul_one]
  rw [← hDet, det_invariant_first_line K a hFirst, hVert, LinearMap.det_smul, pow_succ]
  ring

/-- In affine dimension three, the normalized projective Jacobian has
the same strict sign as the homogeneous linear determinant. -/
theorem normalizedRealProjectiveMap_jacobian_pos_iff (L : V E →L[ℝ] V E) (x : E)
    (h : (L (1, x)).1 ≠ 0) (hDim : Module.finrank ℝ E = 3) :
    0 < (fderiv ℝ (normalizedRealProjectiveMap L) x).toLinearMap.det ↔ 0 < L.toLinearMap.det := by
  rw [normalizedRealProjectiveMap_jacobian L x h, hDim]
  have hh : 0 < (L (1, x)).1 ^ (3 + 1 : ℕ) := by
    change 0 < (L (1, x)).1 ^ 4
    rw [show (L (1, x)).1 ^ 4 = ((L (1, x)).1 ^ 2) ^ 2 from by ring]
    exact pow_pos (sq_pos_of_ne_zero h) 2
  exact (mul_pos_iff_of_pos_left hh).symm

end

end Uniruledness.AbelianCover
