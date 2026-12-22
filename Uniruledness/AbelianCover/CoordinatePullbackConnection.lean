import Uniruledness.AbelianCover.CoordinateGaussVariation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Change of coordinates for the Levi-Civita connection. -/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ

omit [DecidableEq J] in
/-- The matrix of the coordinate differential in the standard bases. -/
def coordinateJacobianMatrix (f : V I → V J) (x : V I) : Matrix J I ℝ :=
  LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap

omit [Fintype J] [DecidableEq J] in
@[simp] theorem coordinateJacobianMatrix_mulVec (f : V I → V J) (x v : V I) :
    coordinateJacobianMatrix f x *ᵥ v = fderiv ℝ f x v := LinearMap.toMatrix'_mulVec _ _

/-- The coordinate pullback metric by a map between coordinate domains. -/
def coordinateMetricPullback (g : V J → Matrix J J ℝ) (f : V I → V J) (x : V I) : Matrix I I ℝ :=
  let A := coordinateJacobianMatrix f x
  Aᵀ * g (f x) * A

omit [DecidableEq J] in
/-- The matrix pullback pairs vectors by applying the differential to both. -/
theorem coordinateMetricPullback_pair (g : V J → Matrix J J ℝ) (f : V I → V J) (x u w : V I) :
    u ⬝ᵥ (coordinateMetricPullback g f x *ᵥ w) =
      fderiv ℝ f x u ⬝ᵥ (g (f x) *ᵥ fderiv ℝ f x w) := by
  let D := fderiv ℝ f x
  let A := LinearMap.toMatrix' D.toLinearMap
  have hA (v : V I) : A *ᵥ v = D v := LinearMap.toMatrix'_mulVec _ _
  change u ⬝ᵥ ((Aᵀ * g (f x) * A) *ᵥ w) = D u ⬝ᵥ (g (f x) *ᵥ D w)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, hA, hA]

omit [DecidableEq J] in
theorem coordinateMetricPullback_apply (g : V J → Matrix J J ℝ) (f : V I → V J) (x : V I) (i j : I) :
    coordinateMetricPullback g f x i j =
      fderiv ℝ f x (Pi.single i 1) ⬝ᵥ (g (f x) *ᵥ fderiv ℝ f x (Pi.single j 1)) := by
  have h := coordinateMetricPullback_pair g f x (Pi.single i 1) (Pi.single j 1)
  rw [single_one_dotProduct, Matrix.mulVec, dotProduct_single_one] at h
  exact h

omit [DecidableEq J] in
/-- The pullback metric has one fewer derivative than the coordinate map. -/
theorem coordinateMetricPullback_contDiffAt (g : V J → Matrix J J ℝ) (f : V I → V J) (x : V I)
    {n : ℕ∞ω} (hf : ContDiffAt ℝ (n + 1) f x)
    (hg : ∀ i j, ContDiffAt ℝ n (fun y => g y i j) (f x)) (i j : I) :
    ContDiffAt ℝ n (fun z => coordinateMetricPullback g f z i j) x := by
  let D := fderiv ℝ f
  have hD (a : I) : ContDiffAt ℝ n (fun z => D z (Pi.single a 1)) x :=
    hf.fderiv_right_succ.clm_apply contDiffAt_const
  have hU (a : I) (b : J) : ContDiffAt ℝ n (fun z => D z (Pi.single a 1) b) x :=
    (contDiff_apply ℝ (fun _ : J => ℝ) b).contDiffAt.comp x (hD a)
  have hG (a b : J) := (hg a b).comp x (hf.of_le le_self_add)
  simp_rw [coordinateMetricPullback_apply, dotProduct, Matrix.mulVec]
  exact ContDiffAt.sum fun a _ => (hU i a).mul (ContDiffAt.sum fun b _ => (hG a b).mul (hU j b))

/-- Pullback by an invertible differential preserves nonsingularity. -/
theorem coordinateMetricPullback_isUnit_det (g : V J → Matrix J J ℝ) (f : V I → V J) (x : V I)
    (L : V I ≃L[ℝ] V J) (hL : HasFDerivAt f (L : V I →L[ℝ] V J) x)
    (hG : IsUnit (g (f x)).det) : IsUnit (coordinateMetricPullback g f x).det := by
  let A := LinearMap.toMatrix' L.toLinearEquiv.toLinearMap
  let B := LinearMap.toMatrix' L.symm.toLinearEquiv.toLinearMap
  have hAB : A * B = 1 := by
    have hId : LinearMap.toMatrix' (LinearMap.id : V J →ₗ[ℝ] V J) = (1 : Matrix J J ℝ) := LinearMap.toMatrix'_id
    rw [← hId, ← LinearMap.toMatrix'_comp]
    apply congrArg (LinearMap.toMatrix' : (V J →ₗ[ℝ] V J) → Matrix J J ℝ)
    apply LinearMap.ext
    intro v
    exact L.apply_symm_apply v
  have hBA : B * A = 1 := by
    have hId : LinearMap.toMatrix' (LinearMap.id : V I →ₗ[ℝ] V I) = (1 : Matrix I I ℝ) := LinearMap.toMatrix'_id
    rw [← hId, ← LinearMap.toMatrix'_comp]
    apply congrArg (LinearMap.toMatrix' : (V I →ₗ[ℝ] V I) → Matrix I I ℝ)
    apply LinearMap.ext
    intro v
    exact L.symm_apply_apply v
  have hTB : Bᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, hAB, Matrix.transpose_one]
  have hMetric : coordinateMetricPullback g f x = Aᵀ * g (f x) * A := by
    unfold coordinateMetricPullback coordinateJacobianMatrix
    rw [hL.fderiv]
    rfl
  have hInv : (B * (g (f x))⁻¹ * Bᵀ) * coordinateMetricPullback g f x = 1 := by
    rw [hMetric]
    calc
      _ = B * ((g (f x))⁻¹ * ((Bᵀ * Aᵀ) * (g (f x) * A))) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hTB, Matrix.one_mul, ← Matrix.mul_assoc (g (f x))⁻¹,
        Matrix.nonsing_inv_mul _ hG, Matrix.one_mul, hBA]
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  have h := congrArg (fun w => (B * (g (f x))⁻¹ * Bᵀ) *ᵥ w) huv
  simpa only [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec] using h

set_option maxHeartbeats 1900000 in
/-- The pullback Levi-Civita connection is the original connection transported
by the differential, plus the second derivative of the change of coordinates. -/
theorem coordinateChristoffel_pullback (g : V J → Matrix J J ℝ) (f : V I → V J) (x : V I)
    (L : V I ≃L[ℝ] V J) (hL : HasFDerivAt f (L : V I →L[ℝ] V J) x)
    (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) (f x)) (hG : IsUnit (g (f x)).det)
    (hSymm : ∀ᶠ y in 𝓝 (f x), ∀ i j, g y i j = g y j i) (i j : I) :
    (fun k => coordinateChristoffel (coordinateMetricPullback g f) x k i j) =
      L.symm (fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) +
        coordinateConnectionMatrix (coordinateChristoffel g (f x)) (L (Pi.single i 1)) *ᵥ L (Pi.single j 1)) := by
  let e (i : I) : V I := Pi.single i 1
  let h := coordinateMetricPullback g f
  let D := fderiv ℝ f
  let T := fderiv ℝ D x
  let C := coordinateConnectionMatrix (coordinateChristoffel g (f x))
  let H (a b : V I) := T a b + C (L a) *ᵥ L b
  let Γ (k i j : I) := L.symm (H (e i) (e j)) k
  have hΓSymm (k i j : I) : Γ k i j = Γ k j i := by
    have hM (u w : V J) : C u *ᵥ w = C w *ᵥ u := by
      funext l
      simp only [C, Matrix.mulVec, dotProduct, coordinateConnectionMatrix, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [coordinateChristoffel_lower_indices_symm g (f x) hSymm l b a]
      ring
    have hT := hf.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField, le_rfl])
    change L.symm (T (e i) (e j) + C (L (e i)) *ᵥ L (e j)) k = _
    rw [hT (e i) (e j), hM (L (e i)) (L (e j))]
  have hLower (k i j : I) : coordinateConnectionLowered (h x) Γ k i j =
      L (e k) ⬝ᵥ (g (f x) *ᵥ H (e i) (e j)) := by
    have hP := coordinateMetricPullback_pair g f x (e k) (L.symm (H (e i) (e j)))
    rw [hL.fderiv, show e k = Pi.single k 1 from rfl, single_one_dotProduct, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hP
    exact hP
  have hCompat (i j k : I) : metricCoordinateDerivative h x i j k =
      coordinateConnectionLowered (h x) Γ k i j + coordinateConnectionLowered (h x) Γ j i k := by
    let l (t : ℝ) := x + t • e i
    have hLine : HasDerivAt l (e i) 0 := by
      simpa only [l, one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add x)
    have hl₀ : l 0 = x := by simp [l]
    have hF : HasDerivAt (f ∘ l) (L (e i)) 0 :=
      (hl₀.symm ▸ hL).comp_hasDerivAt 0 hLine
    have hD : DifferentiableAt ℝ D x := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hD' : HasFDerivAt D T (l 0) := by rw [hl₀]; exact hD.hasFDerivAt
    have hDl : HasDerivAt (D ∘ l) (T (e i)) 0 := hD'.comp_hasDerivAt 0 hLine
    have hU (a : I) : HasDerivAt (fun t => D (l t) (e a)) (T (e i) (e a)) 0 := by
      simpa only [Function.comp_def, map_zero, add_zero] using hDl.clm_apply (hasDerivAt_const (0 : ℝ) (e a))
    have hPair := coordinateMetricPairAlong_covariant_hasDerivAt g (f ∘ l)
      (fun t => D (l t) (e j)) (fun t => D (l t) (e k)) 0 _ _ _ hF (hU j) (hU k)
      (by simpa only [Function.comp_apply, hl₀] using hg)
      (by simpa only [Function.comp_apply, hl₀] using hG)
      (by simpa only [Function.comp_apply, hl₀] using hSymm)
    have hP : HasDerivAt (fun t => h (l t) j k)
        (H (e i) (e j) ⬝ᵥ (g (f x) *ᵥ L (e k)) + L (e j) ⬝ᵥ (g (f x) *ᵥ H (e i) (e k))) 0 := by
      have h' : HasDerivAt (fun t => D (l t) (e j) ⬝ᵥ (g (f (l t)) *ᵥ D (l t) (e k)))
          (H (e i) (e j) ⬝ᵥ (g (f x) *ᵥ L (e k)) + L (e j) ⬝ᵥ (g (f x) *ᵥ H (e i) (e k))) 0 := by
        simpa only [C, H, D, hl₀, Function.comp_def, hL.fderiv, ContinuousLinearEquiv.coe_coe] using hPair
      exact h'.congr_of_eventuallyEq (Eventually.of_forall fun t => coordinateMetricPullback_apply g f (l t) j k)
    have hh : DifferentiableAt ℝ (fun z => h z j k) x := by
      have hG' (a b : J) : DifferentiableAt ℝ (fun z => g (f z) a b) x :=
        (hg a b).comp x hL.differentiableAt
      have hJ (a : I) (b : J) : DifferentiableAt ℝ (fun z => D z (e a) b) x :=
        ((ContinuousLinearMap.proj b : V J →L[ℝ] ℝ).differentiableAt).comp x
          (hD.clm_apply (differentiableAt_const (e a)))
      have hEq : (fun z => h z j k) = fun z => D z (e j) ⬝ᵥ (g (f z) *ᵥ D z (e k)) :=
        funext fun z => coordinateMetricPullback_apply g f z j k
      rw [hEq]
      simp only [dotProduct, Matrix.mulVec]
      exact DifferentiableAt.fun_sum fun a _ => (hJ j a).fun_mul
        (DifferentiableAt.fun_sum fun b _ => (hG' a b).fun_mul (hJ k b))
    have hh' : HasFDerivAt (fun z => h z j k) (fderiv ℝ (fun z => h z j k) x) (l 0) := by
      rw [hl₀]
      exact hh.hasFDerivAt
    have hd : HasDerivAt (fun t => h (l t) j k) (metricCoordinateDerivative h x i j k) 0 :=
      hh'.comp_hasDerivAt 0 hLine
    rw [hLower, hLower, hd.deriv.symm.trans hP.deriv,
      coordinateMetricPair_symm (g (f x)) hSymm.self_of_nhds (H (e i) (e j)) (L (e k))]
  have hEq := coordinateChristoffel_unique h x (coordinateMetricPullback_isUnit_det g f x L hL hG) Γ hΓSymm hCompat
  funext k
  exact (congrArg (fun Γ' => Γ' k i j) hEq).symm

/-- The connection transformation in matrix form for a coordinate direction. -/
theorem coordinateConnectionMatrix_pullback (g : V J → Matrix J J ℝ) (f : V I → V J) (x : V I)
    (L : V I ≃L[ℝ] V J) (hL : HasFDerivAt f (L : V I →L[ℝ] V J) x)
    (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) (f x)) (hG : IsUnit (g (f x)).det)
    (hSymm : ∀ᶠ y in 𝓝 (f x), ∀ i j, g y i j = g y j i) (i : I) :
    coordinateJacobianMatrix f x * coordinateConnectionMatrix
        (coordinateChristoffel (coordinateMetricPullback g f) x) (Pi.single i 1) =
      LinearMap.toMatrix' (fderiv ℝ (fderiv ℝ f) x (Pi.single i 1)).toLinearMap +
        coordinateConnectionMatrix (coordinateChristoffel g (f x)) (L (Pi.single i 1)) * coordinateJacobianMatrix f x := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let Γ := coordinateChristoffel (coordinateMetricPullback g f) x
  have hCol : coordinateConnectionMatrix Γ (Pi.single i 1) *ᵥ Pi.single j 1 = fun k => Γ k i j := by
    funext k
    simp [Matrix.col, coordinateConnectionMatrix, Pi.single_apply]
  simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, coordinateJacobianMatrix_mulVec,
    LinearMap.toMatrix'_mulVec, hL.fderiv, ContinuousLinearEquiv.coe_coe]
  change L (coordinateConnectionMatrix Γ (Pi.single i 1) *ᵥ Pi.single j 1) = _
  rw [hCol]
  rw [show (fun k => Γ k i j) = _ from coordinateChristoffel_pullback g f x L hL hf hg hG hSymm i j,
    L.apply_symm_apply]
  rfl

end

end Uniruledness.AbelianCover
