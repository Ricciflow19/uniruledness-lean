import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Smoothness of complex differentiable functions on a finite coordinate space
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set MeasureTheory
open scoped ContDiff Interval

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private abbrev V (n : ℕ) := Fin n → ℂ

private def updateDirection {n : ℕ} (i : Fin n) : ℂ →L[ℂ] V n :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single i 1)

private theorem update_as_affine {n : ℕ} (x : V n) (i : Fin n) (z : ℂ) :
    Function.update x i z = x + updateDirection i (z - x i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [updateDirection]
  · simp [updateDirection, h]

private theorem contDiff_update {n : ℕ} (i : Fin n) {k : ℕ∞ω} :
    ContDiff ℝ k (fun q : V n × ℂ => Function.update q.1 i q.2) := by
  simp only [update_as_affine]
  have hP : ContDiff ℝ k (fun q : V n × ℂ => q.1 i) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).restrictScalars ℝ).contDiff.comp contDiff_fst
  exact contDiff_fst.add (((updateDirection i).restrictScalars ℝ).contDiff.comp (contDiff_snd.sub hP))

/-- Replacing one coordinate by a point of a smaller closed disk keeps
the vector in the larger polydisk. -/
theorem coordinateUpdate_mem_ball {n : ℕ} (i : Fin n) {c x : V n} {R ρ : ℝ}
    (hR : 0 < R) (hρR : ρ < R) (hx : x ∈ ball c ρ) {z : ℂ} (hz : z ∈ closedBall (c i) ρ) :
    Function.update x i z ∈ ball c R := by
  have hnorm : ‖x - c‖ < R := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hx).trans hρR
  rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hR]
  intro j
  by_cases h : j = i
  · subst j
    simp only [Pi.sub_apply, Function.update_self]
    exact (by simpa only [mem_closedBall, dist_eq_norm] using hz : ‖z - c i‖ ≤ ρ).trans_lt hρR
  · simpa only [Pi.sub_apply, Function.update_of_ne h] using (pi_norm_lt_iff hR).mp hnorm j

private theorem hasDerivAt_coordinate_slice {n : ℕ} {f : V n → F} {x : V n}
    (hf : DifferentiableAt ℂ f x) (i : Fin n) :
    HasDerivAt (fun z => f (Function.update x i z)) (fderiv ℂ f x (Pi.single i 1)) (x i) := by
  have hA :
      HasFDerivAt (fun z => x + updateDirection i (z - x i)) (updateDirection i) (x i) := by
    have h := ((updateDirection i).hasFDerivAt.comp (x i) ((hasFDerivAt_id (x i)).sub_const (x i))).const_add x
    simpa only [ContinuousLinearMap.comp_id, Function.comp_apply, id_eq] using h
  have hx : x + updateDirection i (x i - x i) = x := by simp
  have hF : HasFDerivAt f (fderiv ℂ f x) (x + updateDirection i (x i - x i)) := hx.symm ▸ hf.hasFDerivAt
  have h := (hF.comp (x i) hA).hasDerivAt
  have hEq : (fun z => f (Function.update x i z)) = f ∘ (fun z => x + updateDirection i (z - x i)) :=
    funext fun z => congrArg f (update_as_affine x i z)
  rw [hEq]
  simpa only [ContinuousLinearMap.comp_apply, updateDirection,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using h

private theorem differentiableOn_coordinate_slice {n : ℕ} {f : V n → F} {S : Set (V n)} (hS : IsOpen S)
    (hf : DifferentiableOn ℂ f S) (i : Fin n) (x : V n) {T : Set ℂ}
    (h : MapsTo (Function.update x i) T S) :
    DifferentiableOn ℂ (fun z => f (Function.update x i z)) T := by
  intro z hz
  have hA : DifferentiableAt ℂ (Function.update x i) z := by
    have hEq : Function.update x i = fun z => x + updateDirection i (z - x i) := funext (update_as_affine x i)
    rw [hEq]
    fun_prop
  exact (((hf _ (h hz)).differentiableAt (hS.mem_nhds (h hz))).comp z hA).differentiableWithinAt

variable [CompleteSpace F]

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A coordinate derivative is given by the single-variable Cauchy
formula on the corresponding circle inside the common polydisk. -/
theorem complexDerivative_coordinate_circleIntegral {n : ℕ} {f : V n → F} {S : Set (V n)}
    (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) (c : V n) {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hBall : ball c R ⊆ S) (i : Fin n) {x : V n} (hx : x ∈ ball c ρ) :
    (∮ z in C(c i, ρ), (1 / (z - x i) ^ 2) • f (Function.update x i z)) =
      (2 * Real.pi * I) • fderiv ℂ f x (Pi.single i 1) := by
  have hR := hρ.trans hρR
  have hxS := hBall (ball_subset_ball hρR.le hx)
  have hCoord : x i ∈ ball (c i) ρ := by
    rw [mem_ball, dist_eq_norm]
    exact (pi_norm_lt_iff hρ).mp (by simpa only [mem_ball, dist_eq_norm] using hx) i
  have hSlice : DifferentiableOn ℂ (fun z => f (Function.update x i z)) (closedBall (c i) ρ) :=
    differentiableOn_coordinate_slice hS hf i x fun z hz => hBall (coordinateUpdate_mem_ball i hR hρR hx hz)
  have hDeriv := (hasDerivAt_coordinate_slice ((hf x hxS).differentiableAt (hS.mem_nhds hxS)) i).deriv
  have hCauchy := hSlice.circleIntegral_one_div_sub_pow_smul 1 hCoord
  simpa only [Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one, hDeriv] using hCauchy


set_option maxHeartbeats 4800000 in
private theorem contDiffOn_coordinateDerivative_ball {n : ℕ} {f : V n → F} {S : Set (V n)}
    (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) {k : ℕ}
    (hSmooth : ContDiffOn ℝ k f S) (c : V n) {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hBall : ball c R ⊆ S) (i : Fin n) :
    ContDiffOn ℝ k (fun x => fderiv ℂ f x (Pi.single i 1)) (ball c ρ) := by
  let arc := circleMap (c i) ρ
  let D : Set (V n × ℝ) := ball c ρ ×ˢ [[0, 2 * Real.pi]]
  let g (q : V n × ℝ) := Function.update q.1 i (arc q.2)
  have hArc : ContDiff ℝ k arc := contDiff_circleMap _ _
  have hg : ContDiff ℝ k g := (contDiff_update i).comp (contDiff_fst.prodMk (hArc.comp contDiff_snd))
  have onSphere (θ : ℝ) : arc θ ∈ sphere (c i) ρ := circleMap_mem_sphere _ hρ.le _
  have hMaps : MapsTo g D S := by
    intro q hq
    exact hBall (coordinateUpdate_mem_ball i (hρ.trans hρR) hρR hq.1 (sphere_subset_closedBall (onSphere q.2)))
  have hf' : ContDiffOn ℝ k (f ∘ g) D := hSmooth.comp hg.contDiffOn hMaps
  let δ (q : V n × ℝ) := arc q.2 - q.1 i
  have hd : ContDiff ℝ k δ :=
    (hArc.comp contDiff_snd).sub
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).restrictScalars ℝ).contDiff.comp
        contDiff_fst)
  have hd₀ (q : V n × ℝ) (hq : q ∈ D) : δ q ≠ 0 := by
    have hi : q.1 i ∈ ball (c i) ρ := by
      rw [mem_ball, dist_eq_norm]
      have h := hq.1
      rw [mem_ball, dist_eq_norm] at h
      exact (pi_norm_lt_iff hρ).mp h i
    intro he
    have h := mem_sphere.mp (onSphere q.2)
    have he' : arc q.2 = q.1 i := sub_eq_zero.mp he
    rw [he'] at h
    exact (mem_ball.mp hi).ne h
  have hKernel : ContDiffOn ℝ k (fun q : V n × ℝ => (1 : ℂ) / δ q ^ 2) D := by
    intro q hq
    have hInvℂ : AnalyticAt ℂ (Inv.inv : ℂ → ℂ) (δ q ^ 2) :=
      analyticAt_inv (pow_ne_zero 2 (hd₀ q hq))
    have hInv : ContDiffAt ℝ k (Inv.inv : ℂ → ℂ) (δ q ^ 2) :=
      (hInvℂ.restrictScalars (𝕜 := ℝ)).contDiffAt
    simpa only [one_div, Function.comp_def] using
      hInv.comp_contDiffWithinAt q ((hd.pow 2).contDiffWithinAt)
  have hArc' : ContDiff ℝ k (fun q : V n × ℝ => deriv arc q.2) := by
    simp only [arc, deriv_circleMap]
    exact ((contDiff_circleMap 0 ρ).comp contDiff_snd).mul contDiff_const
  let H (x : V n) (θ : ℝ) := deriv arc θ • ((1 / (arc θ - x i) ^ 2) • f (g (x, θ)))
  have hH : ContDiffOn ℝ k H.uncurry D := hArc'.contDiffOn.smul (hKernel.smul hf')
  have hIntegral : ContDiffOn ℝ k (fun x => ∫ θ in 0..2 * Real.pi, H x θ) (ball c ρ) :=
    hH.parametric_intervalIntegral isOpen_ball
  let a : ℂ := 2 * Real.pi * I
  have ha : a ≠ 0 := by
    dsimp [a]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  apply (hIntegral.const_smul a⁻¹).congr
  intro x hx
  have h := complexDerivative_coordinate_circleIntegral hS hf c hρ hρR hBall i hx
  have hScaled := congrArg (fun v : F => a⁻¹ • v) h
  have hCancel : a⁻¹ • ((2 * Real.pi * I : ℂ) • fderiv ℂ f x (Pi.single i 1)) =
      fderiv ℂ f x (Pi.single i 1) := inv_smul_smul₀ ha _
  simpa only [circleIntegral, H, arc, g, hCancel] using hScaled.symm

private theorem contDiffOn_coordinateDerivative {n : ℕ} {f : V n → F} {S : Set (V n)}
    (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) {k : ℕ}
    (hSmooth : ContDiffOn ℝ k f S) (i : Fin n) :
    ContDiffOn ℝ k (fun x => fderiv ℂ f x (Pi.single i 1)) S := by
  intro c hc
  obtain ⟨R, hR, hBall⟩ := Metric.isOpen_iff.mp hS c hc
  have hρ : 0 < R / 2 := by positivity
  have hρR : R / 2 < R := by linarith
  have h := contDiffOn_coordinateDerivative_ball hS hf hSmooth c hρ hρR hBall i
  exact ((h c (mem_ball_self hρ)).contDiffAt (ball_mem_nhds c hρ)).contDiffWithinAt


private def coordinateDerivativeAssembly {n : ℕ} (i : Fin n) : F →L[ℂ] (V n →L[ℂ] F) :=
  ContinuousLinearMap.smulRightL ℂ (V n) F
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i)

omit [CompleteSpace F] in
private theorem continuousLinearMap_eq_sum_coordinateAssembly {n : ℕ} (A : V n →L[ℂ] F) :
    A = ∑ i : Fin n, coordinateDerivativeAssembly i (A (Pi.single i 1)) := by
  ext v
  simp only [sum_apply, coordinateDerivativeAssembly, ContinuousLinearMap.smulRightL_apply_apply]
  calc
    A v = A (∑ i : Fin n, v i • Pi.single i 1) := congrArg A (pi_eq_sum_univ' v)
    _ = ∑ i : Fin n, v i • A (Pi.single i 1) := by simp only [map_sum, map_smul]

private theorem contDiffOn_realDerivative {n : ℕ} {f : V n → F} {S : Set (V n)}
    (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) {k : ℕ}
    (hSmooth : ContDiffOn ℝ k f S) : ContDiffOn ℝ k (fderiv ℝ f) S := by
  have hA (i : Fin n) :
      ContDiffOn ℝ k (fun x => coordinateDerivativeAssembly i (fderiv ℂ f x (Pi.single i 1))) S :=
    ((coordinateDerivativeAssembly i).restrictScalars ℝ).contDiff.comp_contDiffOn
      (contDiffOn_coordinateDerivative hS hf hSmooth i)
  have hSum : ContDiffOn ℝ k (fun x => ∑ i : Fin n,
      coordinateDerivativeAssembly i (fderiv ℂ f x (Pi.single i 1))) S :=
    ContDiffOn.sum fun i _ => hA i
  let R := ContinuousLinearMap.restrictScalarsL ℂ (V n) F ℝ ℝ
  apply (R.contDiff.comp_contDiffOn hSum).congr
  intro x hx
  rw [((hf x hx).differentiableAt (hS.mem_nhds hx)).fderiv_restrictScalars (𝕜 := ℝ)]
  exact congrArg R (continuousLinearMap_eq_sum_coordinateAssembly (fderiv ℂ f x))

set_option maxHeartbeats 5500000 in
/-- A complex differentiable map on an open set in a finite complex
coordinate space is infinitely differentiable over the reals. -/
theorem contDiffOn_real_of_complexDifferentiableOn {n : ℕ} {f : (Fin n → ℂ) → F}
    {S : Set (Fin n → ℂ)} (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) :
    ContDiffOn ℝ ∞ f S := by
  have hReal : DifferentiableOn ℝ f S := hf.restrictScalars ℝ
  rw [contDiffOn_infty]
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr hReal.continuousOn
  | succ k ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hS]
      exact ⟨hReal, fun h => (by simp at h), contDiffOn_realDerivative hS hf ih⟩

end

end Uniruledness.AbelianCover
