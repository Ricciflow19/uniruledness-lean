import Uniruledness.AbelianCover.CoordinatePullbackConnection
import Mathlib.Analysis.Normed.Ring.Units

/-! Matrix directional derivatives and curvature under change of coordinates. -/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J K : Type*}

/-- The entrywise directional derivative of a matrix field. -/
def matrixDirectionalDerivative (A : E → Matrix I J ℝ) (x u : E) : Matrix I J ℝ :=
  Matrix.of fun i j => fderiv ℝ (fun y => A y i j) x u

theorem matrixDirectionalDerivative_congr {A B : E → Matrix I J ℝ} {x u : E}
    (h : A =ᶠ[𝓝 x] B) : matrixDirectionalDerivative A x u = matrixDirectionalDerivative B x u := by
  ext i j
  have he : (fun y => A y i j) =ᶠ[𝓝 x] fun y => B y i j := h.mono fun y hy => congrFun (congrFun hy i) j
  exact congrArg (fun L : E →L[ℝ] ℝ => L u) (he.fderiv_eq (𝕜 := ℝ))

theorem matrixDirectionalDerivative_add (A B : E → Matrix I J ℝ) (x u : E)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hB : ∀ i j, DifferentiableAt ℝ (fun y => B y i j) x) :
    matrixDirectionalDerivative (fun y => A y + B y) x u =
      matrixDirectionalDerivative A x u + matrixDirectionalDerivative B x u := by
  ext i j
  exact congrArg (fun L : E →L[ℝ] ℝ => L u) ((hA i j).hasFDerivAt.add (hB i j).hasFDerivAt).fderiv

theorem matrixDirectionalDerivative_mul [Fintype J] (A : E → Matrix I J ℝ) (B : E → Matrix J K ℝ)
    (x u : E) (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hB : ∀ j k, DifferentiableAt ℝ (fun y => B y j k) x) :
    matrixDirectionalDerivative (fun y => A y * B y) x u =
      matrixDirectionalDerivative A x u * B x + A x * matrixDirectionalDerivative B x u := by
  ext i k
  have hD := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hA i j).hasFDerivAt.fun_mul (hB j k).hasFDerivAt
  have h := congrArg (fun L : E →L[ℝ] ℝ => L u) hD.fderiv
  simpa only [matrixDirectionalDerivative, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
    smul_apply, add_apply, sum_apply, smul_eq_mul, Finset.sum_add_distrib, mul_comm, add_comm] using h

/-- A matrix change of frame carries the curvature of a connection to the
curvature of the transformed connection. This identity also applies to
rectangular change-of-coordinate matrices. -/
theorem coordinateCurvature_matrixChange_identity [Fintype I] [Fintype J]
    (A dAᵢ dAⱼ d₂A : Matrix J I ℝ) (Bᵢ Bⱼ dᵢBⱼ dⱼBᵢ : Matrix I I ℝ)
    (Nᵢ Nⱼ dᵢNⱼ dⱼNᵢ : Matrix J J ℝ)
    (hᵢ : dAᵢ = A * Bᵢ - Nᵢ * A) (hⱼ : dAⱼ = A * Bⱼ - Nⱼ * A)
    (hdᵢ : dAᵢ * Bⱼ + A * dᵢBⱼ = d₂A + dᵢNⱼ * A + Nⱼ * dAᵢ)
    (hdⱼ : dAⱼ * Bᵢ + A * dⱼBᵢ = d₂A + dⱼNᵢ * A + Nᵢ * dAⱼ) :
    A * (dᵢBⱼ - dⱼBᵢ + Bᵢ * Bⱼ - Bⱼ * Bᵢ) =
      (dᵢNⱼ - dⱼNᵢ + Nᵢ * Nⱼ - Nⱼ * Nᵢ) * A := by
  have hdᵢ' : A * dᵢBⱼ = d₂A + dᵢNⱼ * A + Nⱼ * dAᵢ - dAᵢ * Bⱼ := by
    rw [← hdᵢ]
    abel
  have hdⱼ' : A * dⱼBᵢ = d₂A + dⱼNᵢ * A + Nᵢ * dAⱼ - dAⱼ * Bᵢ := by
    rw [← hdⱼ]
    abel
  have hExpand : A * (dᵢBⱼ - dⱼBᵢ + Bᵢ * Bⱼ - Bⱼ * Bᵢ) =
      A * dᵢBⱼ - A * dⱼBᵢ + (A * Bᵢ) * Bⱼ - (A * Bⱼ) * Bᵢ := by
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc]
  rw [hExpand, hdᵢ', hdⱼ', hᵢ, hⱼ]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
  abel

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ

omit [DecidableEq J] in
theorem coordinateJacobianMatrix_contDiffAt (f : V I → V J) (x : V I) {n : ℕ∞ω}
    (hf : ContDiffAt ℝ (n + 1) f x) (i : J) (j : I) :
    ContDiffAt ℝ n (fun y => coordinateJacobianMatrix f y i j) x := by
  have h := hf.fderiv_right_succ.clm_apply (contDiffAt_const (c := (Pi.single j 1 : V I)))
  exact (contDiff_apply ℝ (fun _ : J => ℝ) i).contDiffAt.comp x h

omit [DecidableEq J] in
theorem matrixDirectionalDerivative_coordinateJacobianMatrix (f : V I → V J) (x u : V I)
    (hf : ContDiffAt ℝ 2 f x) :
    matrixDirectionalDerivative (coordinateJacobianMatrix f) x u =
      LinearMap.toMatrix' (fderiv ℝ (fderiv ℝ f) x u).toLinearMap := by
  ext i j
  let P : (V I →L[ℝ] V J) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ (V J) (Pi.single j 1))
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact congrArg (fun L : V I →L[ℝ] ℝ => L u) (P.hasFDerivAt.comp x hD.hasFDerivAt).fderiv

omit [DecidableEq I] [DecidableEq J] in
theorem coordinateConnectionMatrix_family_contDiffAt
    (Γ : V J → J → J → J → ℝ) (f w : V I → V J) (x : V I) {n : ℕ∞ω}
    (hΓ : ∀ k i j, ContDiffAt ℝ n (fun y => Γ y k i j) (f x))
    (hf : ContDiffAt ℝ n f x) (hw : ContDiffAt ℝ n w x) (i j : J) :
    ContDiffAt ℝ n (fun y => coordinateConnectionMatrix (Γ (f y)) (w y) i j) x := by
  apply ContDiffAt.sum
  intro k _
  exact ((contDiff_apply ℝ (fun _ : J => ℝ) k).contDiffAt.comp x hw).mul ((hΓ i k j).comp x hf)

omit [DecidableEq I] [DecidableEq J] in
/-- Differentiate the connection matrix with a moving base and a moving input. -/
theorem matrixDirectionalDerivative_coordinateConnectionMatrix
    (Γ : V J → J → J → J → ℝ) (f w : V I → V J) (x u : V I)
    (hΓ : ∀ k i j, DifferentiableAt ℝ (fun y => Γ y k i j) (f x))
    (hf : DifferentiableAt ℝ f x) (hw : DifferentiableAt ℝ w x) :
    matrixDirectionalDerivative (fun y => coordinateConnectionMatrix (Γ (f y)) (w y)) x u =
      coordinateConnectionMatrix (fun k i j => fderiv ℝ (fun y => Γ y k i j) (f x) (fderiv ℝ f x u)) (w x) +
      coordinateConnectionMatrix (Γ (f x)) (fderiv ℝ w x u) := by
  ext i j
  have hW (k : J) := (ContinuousLinearMap.proj k : V J →L[ℝ] ℝ).hasFDerivAt.comp x hw.hasFDerivAt
  have hG (k : J) := (hΓ i k j).hasFDerivAt.comp x hf.hasFDerivAt
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => (hW k).fun_mul (hG k)
  have hDer := congrArg (fun L : V I →L[ℝ] ℝ => L u) h.fderiv
  simpa only [matrixDirectionalDerivative, coordinateConnectionMatrix, Matrix.of_apply, Matrix.add_apply,
    sum_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.proj_apply, add_apply, Finset.sum_add_distrib, smul_eq_mul, Function.comp_apply,
    mul_comm] using hDer

/-- The curvature matrix obtained by commuting directional covariant derivatives. -/
def coordinateCurvatureEndomorphism (g : V J → Matrix J J ℝ) (x u v : V J) : Matrix J J ℝ :=
  let C (w : V J) (y : V J) := coordinateConnectionMatrix (coordinateChristoffel g y) w
  matrixDirectionalDerivative (C v) x u - matrixDirectionalDerivative (C u) x v +
    C u x * C v x - C v x * C u x

omit [DecidableEq I] [DecidableEq J] in
private theorem eventually_hasFDerivAt_equiv (f : V I → V J) (x : V I)
    (hf : ContDiffAt ℝ 1 f x) (L : V I ≃L[ℝ] V J) (hL : HasFDerivAt f (L : V I →L[ℝ] V J) x) :
    ∀ᶠ y in 𝓝 x, ∃ L' : V I ≃L[ℝ] V J, HasFDerivAt f (L' : V I →L[ℝ] V J) y := by
  let C := ContinuousLinearMap.compL ℝ (V I) (V J) (V I) (L.symm : V J →L[ℝ] V I)
  have hC : C (fderiv ℝ f x) = 1 := by
    rw [hL.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    exact L.symm_apply_apply v
  have hUnit : ∀ᶠ y in 𝓝 x, IsUnit (C (fderiv ℝ f y)) := by
    have h : ContinuousAt (C ∘ fderiv ℝ f) x :=
      C.continuous.continuousAt.comp ((hf.fderiv_right (m := 0) (by simp)).continuousAt)
    have hu : IsUnit ((C ∘ fderiv ℝ f) x) := by
      rw [Function.comp_apply, hC]
      exact isUnit_one
    exact h.eventually (Units.isOpen.eventually_mem hu)
  filter_upwards [hUnit, hf.eventually (by simp)] with y hy hDiff
  obtain ⟨U, hU⟩ := hy
  let L' := (ContinuousLinearEquiv.ofUnit U).trans L
  have hL' : (L' : V I →L[ℝ] V J) = fderiv ℝ f y := by
    apply ContinuousLinearMap.ext
    intro v
    change L ((U : V I →L[ℝ] V I) v) = _
    rw [hU]
    exact L.apply_symm_apply (fderiv ℝ f y v)
  refine ⟨L', ?_⟩
  rw [hL']
  exact (hDiff.differentiableAt one_ne_zero).hasFDerivAt

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem matrixDirectionalDerivative_second_symm (A : V I → Matrix J I ℝ) (x u v : V I)
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun y => A y i j) x) :
    matrixDirectionalDerivative (fun y => matrixDirectionalDerivative A y v) x u =
      matrixDirectionalDerivative (fun y => matrixDirectionalDerivative A y u) x v := by
  ext i j
  let f (y : V I) := A y i j
  have hF : ContDiffAt ℝ 2 f x := hA i j
  have hD := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hEval (a : V I) : fderiv ℝ (fun y => fderiv ℝ f y a) x =
      (ContinuousLinearMap.apply ℝ ℝ a).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp x hD.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fun y => fderiv ℝ f y u) x v
  rw [hEval v, hEval u]
  exact hF.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField, le_rfl]) u v

set_option maxHeartbeats 3200000 in
/-- The curvature endomorphism of the pullback metric is transported by the
coordinate Jacobian. -/
theorem coordinateCurvatureEndomorphism_pullback_basis (g : V J → Matrix J J ℝ)
    (f : V I → V J) (x : V I) (L : V I ≃L[ℝ] V J) (hL : HasFDerivAt f (L : V I →L[ℝ] V J) x)
    (hf : ContDiffAt ℝ 3 f x) (hg : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) (f x))
    (hG : IsUnit (g (f x)).det) (hSymm : ∀ᶠ y in 𝓝 (f x), ∀ a b, g y a b = g y b a) (i j : I) :
    coordinateJacobianMatrix f x * coordinateCurvatureEndomorphism (coordinateMetricPullback g f) x
      (Pi.single i 1) (Pi.single j 1) =
    coordinateCurvatureEndomorphism g (f x) (L (Pi.single i 1)) (L (Pi.single j 1)) * coordinateJacobianMatrix f x := by
  let e (i : I) : V I := Pi.single i 1
  let A := coordinateJacobianMatrix f
  let H := coordinateMetricPullback g f
  let D := fderiv ℝ f
  let B (i : I) (y : V I) := coordinateConnectionMatrix (coordinateChristoffel H y) (e i)
  let Γ := coordinateChristoffel g
  let N (i : I) (y : V I) := coordinateConnectionMatrix (Γ (f y)) (D y (e i))
  let dA (i : I) (y : V I) := matrixDirectionalDerivative A y (e i)
  have hf₂ : ContDiffAt ℝ 2 f x := hf.of_le (by norm_num)
  have hf₁ : ContDiffAt ℝ 1 f x := hf.of_le (by norm_num)
  have hD (i : I) : ContDiffAt ℝ 1 (fun y => D y (e i)) x :=
    (hf₂.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hA (a : J) (b : I) : ContDiffAt ℝ 2 (fun y => A y a b) x := by
    exact coordinateJacobianMatrix_contDiffAt f x (by convert hf using 1; norm_num) a b
  have hH (a b : I) : ContDiffAt ℝ 2 (fun y => H y a b) x := by
    exact coordinateMetricPullback_contDiffAt g f x (by convert hf using 1; norm_num) hg a b
  have hΓ (a b c : J) : ContDiffAt ℝ 1 (fun y => Γ y a b c) (f x) :=
    coordinateChristoffel_contDiffAt hg hG a b c
  have hΓH (a b c : I) : ContDiffAt ℝ 1 (fun y => coordinateChristoffel H y a b c) x :=
    coordinateChristoffel_contDiffAt hH (coordinateMetricPullback_isUnit_det g f x L hL hG) a b c
  have hBd (k a b : I) : DifferentiableAt ℝ (fun y => B k y a b) x :=
    (coordinateConnectionMatrix_family_contDiffAt (coordinateChristoffel H) id (fun _ => e k) x
      hΓH contDiffAt_id contDiffAt_const a b).differentiableAt one_ne_zero
  have hNd (k : I) (a b : J) : DifferentiableAt ℝ (fun y => N k y a b) x :=
    (coordinateConnectionMatrix_family_contDiffAt Γ f (fun y => D y (e k)) x
      hΓ hf₁ (hD k) a b).differentiableAt one_ne_zero
  have hAd (a : J) (b : I) := (hA a b).differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hdAd (k : I) (a : J) (b : I) : DifferentiableAt ℝ (fun y => dA k y a b) x :=
    (((hA a b).fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := e k))).differentiableAt one_ne_zero
  have hNearG := coordinateMatrix_eventually_nonsingular_differentiable hg hG
  have hNearSymm := eventually_eventually_nhds.mpr hSymm
  have hTrans (k : I) : (fun y => A y * B k y) =ᶠ[𝓝 x] fun y => dA k y + N k y * A y := by
    filter_upwards [eventually_hasFDerivAt_equiv f x hf₁ L hL, hf₂.eventually (by norm_num),
      hf.continuousAt.tendsto.eventually hNearG, hf.continuousAt.tendsto.eventually hNearSymm] with y hLy hy hGy hSy
    obtain ⟨Ly, hLy⟩ := hLy
    have h := coordinateConnectionMatrix_pullback g f y Ly hLy hy hGy.2 hGy.1 hSy k
    change A y * B k y = _ at h
    simpa only [dA, A, matrixDirectionalDerivative_coordinateJacobianMatrix f y (e k) hy,
      N, D, hLy.fderiv, ContinuousLinearEquiv.coe_coe] using h
  have hdA (k : I) : dA k x = A x * B k x - N k x * A x :=
    (eq_sub_of_add_eq (hTrans k).self_of_nhds.symm)
  have hdTrans (k l : I) : matrixDirectionalDerivative A x (e k) * B l x +
      A x * matrixDirectionalDerivative (B l) x (e k) =
      matrixDirectionalDerivative (dA l) x (e k) + matrixDirectionalDerivative (N l) x (e k) * A x +
        N l x * matrixDirectionalDerivative A x (e k) := by
    have h := matrixDirectionalDerivative_congr (u := e k) (hTrans l)
    rw [matrixDirectionalDerivative_mul A (B l) x (e k) hAd (hBd l),
      matrixDirectionalDerivative_add (dA l) (fun y => N l y * A y) x (e k)
        (hdAd l) (fun a b => DifferentiableAt.fun_sum fun c _ => (hNd l a c).fun_mul (hAd c b)),
      matrixDirectionalDerivative_mul (N l) A x (e k) (hNd l) hAd, ← add_assoc] at h
    exact h
  have hSecond : matrixDirectionalDerivative (dA j) x (e i) = matrixDirectionalDerivative (dA i) x (e j) :=
    matrixDirectionalDerivative_second_symm A x (e i) (e j) hA
  have hdJI := hdTrans j i
  have hCurv := coordinateCurvature_matrixChange_identity (A x) (dA i x) (dA j x)
    (matrixDirectionalDerivative (dA j) x (e i)) (B i x) (B j x)
    (matrixDirectionalDerivative (B j) x (e i)) (matrixDirectionalDerivative (B i) x (e j))
    (N i x) (N j x) (matrixDirectionalDerivative (N j) x (e i)) (matrixDirectionalDerivative (N i) x (e j))
    (hdA i) (hdA j) (hdTrans i j) (by rw [hSecond]; exact hdJI)
  have hNDer (k l : I) : matrixDirectionalDerivative (N l) x (e k) =
      matrixDirectionalDerivative (fun y => coordinateConnectionMatrix (Γ y) (L (e l))) (f x) (L (e k)) +
      coordinateConnectionMatrix (Γ (f x)) (fderiv ℝ D x (e k) (e l)) := by
    have h := matrixDirectionalDerivative_coordinateConnectionMatrix Γ f (fun y => D y (e l)) x (e k)
      (fun a b c => (hΓ a b c).differentiableAt one_ne_zero) hL.differentiableAt ((hD l).differentiableAt one_ne_zero)
    have hEval : fderiv ℝ (fun y => D y (e l)) x (e k) = fderiv ℝ D x (e k) (e l) := by
      have hD' := (hf₂.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact congrArg (fun T : V I →L[ℝ] V J => T (e k))
        ((ContinuousLinearMap.apply ℝ (V J) (e l)).hasFDerivAt.comp x hD'.hasFDerivAt).fderiv
    have hConst := matrixDirectionalDerivative_coordinateConnectionMatrix Γ id (fun _ => L (e l))
      (f x) (L (e k)) (fun a b c => (hΓ a b c).differentiableAt one_ne_zero)
      differentiableAt_id (differentiableAt_const (L (e l)))
    have hZero : coordinateConnectionMatrix (Γ (f x)) (0 : V J) = 0 := by
      ext a b
      simp [coordinateConnectionMatrix]
    simp only [id_eq, fderiv_id, ContinuousLinearMap.id_apply, fderiv_const_apply, zero_apply, hZero, add_zero] at hConst
    simp only [hEval, D, hL.fderiv, ContinuousLinearEquiv.coe_coe] at h
    rw [h, hConst]
  have hSwap := hf₂.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField, le_rfl])
  have hAt (k : I) : N k x = coordinateConnectionMatrix (Γ (f x)) (L (e k)) := by
    simp only [N, D, hL.fderiv, ContinuousLinearEquiv.coe_coe]
  change A x * (matrixDirectionalDerivative (B j) x (e i) - matrixDirectionalDerivative (B i) x (e j) +
    B i x * B j x - B j x * B i x) = _
  rw [hCurv, hNDer i j, hNDer j i, hSwap (e i) (e j), hAt i, hAt j]
  congr 1
  unfold coordinateCurvatureEndomorphism
  dsimp only [Γ, e, D]
  abel

end

end Uniruledness.AbelianCover
