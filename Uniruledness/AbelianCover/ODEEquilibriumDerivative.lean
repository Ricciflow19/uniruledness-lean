import Uniruledness.AbelianCover.SmoothODEInitialData

/-! Differentiating the solution of an autonomous ODE at a stationary trajectory. -/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a b : ℝ}

set_option maxHeartbeats 1100000 in
/-- At a constant solution with square-zero linearization, evaluation of the
solution curve at time `t` has derivative `1 + (t - t₀) Df`. -/
theorem curveIntegral_solution_hasFDerivAt_eval_of_nilpotent (hab : a ≤ b) (t₀ t : Icc a b)
    (f : E → E) (hf : ContDiff ℝ ∞ f) (x₀ : E) (D : E →L[ℝ] E)
    (hD : HasFDerivAt f D x₀) (hNil : ∀ v, D (D v) = 0)
    (γ : E → C(Icc a b, E)) (hγ : DifferentiableAt ℝ γ x₀)
    (hBase : γ x₀ = ContinuousMap.const (Icc a b) x₀)
    (hInt : ∀ᶠ x in 𝓝 x₀, γ x = ContinuousMap.const (Icc a b) x +
      continuousCurveIntegral hab t₀ (continuousMapPostcompose f hf.continuous (γ x))) :
    HasFDerivAt (fun x => γ x t) (ContinuousLinearMap.id ℝ E + ((t : ℝ) - (t₀ : ℝ)) • D) x₀ := by
  let C := C(Icc a b, E)
  let G : C → C := continuousMapPostcompose f hf.continuous
  let K : E →L[ℝ] C := ContinuousLinearMap.const ℝ (Icc a b)
  let J : C →L[ℝ] C := continuousCurveIntegral hab t₀
  let A : C →L[ℝ] C := ContinuousLinearMap.compLeftContinuous ℝ (Icc a b) D
  let W : E →L[ℝ] C := fderiv ℝ γ x₀
  have hG : HasFDerivAt G A (γ x₀) := by
    let B : C →L[ℝ] C := continuousMapApplyCLM
      (continuousMapPostcompose (fderiv ℝ f) (hf.continuous_fderiv (by simp)) (γ x₀))
    have hB : HasFDerivAt G B (γ x₀) :=
      continuousMapPostcompose_hasFDerivAt f (hf.of_le (by simp)) (γ x₀)
    have hBA : B = A := by
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousMap.ext
      intro s
      change fderiv ℝ f (γ x₀ s) (v s) = D (v s)
      rw [hBase, ContinuousMap.const_apply, hD.fderiv]
    rwa [hBA] at hB
  have hJ : HasFDerivAt (fun x => J (G (γ x))) (J.comp (A.comp W)) x₀ :=
    J.hasFDerivAt.comp x₀ (hG.comp x₀ hγ.hasFDerivAt)
  have hW : W = K + J.comp (A.comp W) :=
    ((K.hasFDerivAt.add hJ).congr_of_eventuallyEq hInt).fderiv
  let L : C →L[ℝ] E := ContinuousMap.evalCLM ℝ t
  have hLin : L.comp W = ContinuousLinearMap.id ℝ E + ((t : ℝ) - (t₀ : ℝ)) • D := by
    apply ContinuousLinearMap.ext
    intro v
    have hPoint (s : Icc a b) : W v s = v +
        ∫ u in (t₀ : ℝ)..(s : ℝ), D (W v (projIcc a b hab u)) := by
      exact congrArg (fun T : E →L[ℝ] C => T v s) hW
    have hConst (s : Icc a b) : D (W v s) = D v := by
      have hC : Continuous (fun u => D (W v (projIcc a b hab u))) :=
        D.continuous.comp ((W v).continuous.comp continuous_projIcc)
      rw [hPoint s, map_add, ← D.intervalIntegral_comp_comm (hC.intervalIntegrable _ _)]
      simp [hNil]
    change W v t = v + ((t : ℝ) - (t₀ : ℝ)) • D v
    simp only [hPoint t, hConst, intervalIntegral.integral_const]
  rw [← hLin]
  exact L.hasFDerivAt.comp x₀ hγ.hasFDerivAt

/-- A smooth field with an equilibrium and square-zero linearization admits
solutions on a short interval with an explicit initial-data derivative. -/
theorem exists_equilibrium_ode_curve_family (hab : a ≤ b) (t₀ : Icc a b)
    (f : E → E) (hf : ContDiff ℝ ∞ f) (x₀ : E) (D : E →L[ℝ] E)
    (hZero : f x₀ = 0) (hD : HasFDerivAt f D x₀) (hNil : ∀ v, D (D v) = 0)
    (hSmall : (b - a) * ‖D‖ < 1) :
    ∃ γ : E → C(Icc a b, E), (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ γ x) ∧
      γ x₀ = ContinuousMap.const (Icc a b) x₀ ∧
      (∀ t : Icc a b, HasFDerivAt (fun x => γ x t)
        (ContinuousLinearMap.id ℝ E + ((t : ℝ) - (t₀ : ℝ)) • D) x₀) ∧
      ∀ᶠ x in 𝓝 x₀, γ x = ContinuousMap.const (Icc a b) x +
        continuousCurveIntegral hab t₀ (continuousMapPostcompose f hf.continuous (γ x)) := by
  let γ₀ := ContinuousMap.const (Icc a b) x₀
  have hF : continuousMapPostcompose f hf.continuous γ₀ = 0 := by
    apply ContinuousMap.ext
    intro s
    exact hZero
  have hEq : γ₀ = ContinuousMap.const (Icc a b) x₀ +
      continuousCurveIntegral hab t₀ (continuousMapPostcompose f hf.continuous γ₀) := by
    rw [hF, map_zero, add_zero]
  have hA : ‖continuousMapPostcompose (fderiv ℝ f) (hf.continuous_fderiv (by simp)) γ₀‖ ≤ ‖D‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg D)).mpr fun s => by
      simpa only [continuousMapPostcompose_apply, γ₀, ContinuousMap.const_apply, hD.fderiv] using le_rfl (a := ‖D‖)
  obtain ⟨γ, hγ, hγ₀, hInt⟩ := exists_curveIntegral_solution_eventually_contDiffAt hab t₀ f hf x₀ γ₀ hEq
    ((mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hab)).trans_lt hSmall)
  exact ⟨γ, hγ, hγ₀, fun t => curveIntegral_solution_hasFDerivAt_eval_of_nilpotent hab t₀ t f hf x₀ D
    hD hNil γ (hγ.self_of_nhds.differentiableAt (by simp)) hγ₀ hInt, hInt⟩

end

end Uniruledness.AbelianCover
