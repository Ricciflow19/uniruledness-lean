import Uniruledness.AbelianCover.ContinuousCurveIntegration
import Uniruledness.AbelianCover.ContinuousMapPostcomposition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecificLimits.Normed

/-! Smooth dependence on initial data for the integral equation of an ODE. -/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a b : ℝ}

set_option maxHeartbeats 1700000 in
/-- If the interval length times the supremum of the derivative along a solution
is less than one, nearby initial values have a smoothly varying solution of the
same integral equation in the uniform norm. -/
theorem exists_curveIntegral_solution_eventually_contDiffAt (hab : a ≤ b) (t₀ : Icc a b)
    (f : E → E) (hf : ContDiff ℝ ∞ f) (x₀ : E) (γ₀ : C(Icc a b, E))
    (h₀ : γ₀ = ContinuousMap.const (Icc a b) x₀ +
      continuousCurveIntegral hab t₀ (continuousMapPostcompose f hf.continuous γ₀))
    (hSmall : (b - a) * ‖continuousMapPostcompose (fderiv ℝ f)
      (hf.continuous_fderiv (by simp)) γ₀‖ < 1) :
    ∃ γ : E → C(Icc a b, E), (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ γ x) ∧ γ x₀ = γ₀ ∧
      ∀ᶠ x in 𝓝 x₀, γ x = ContinuousMap.const (Icc a b) x +
        continuousCurveIntegral hab t₀ (continuousMapPostcompose f hf.continuous (γ x)) := by
  let C := C(Icc a b, E)
  let J : C →L[ℝ] C := continuousCurveIntegral hab t₀
  let K : E →L[ℝ] C := ContinuousLinearMap.const ℝ (Icc a b)
  let G : C → C := continuousMapPostcompose f hf.continuous
  let A := continuousMapPostcompose (fderiv ℝ f) (hf.continuous_fderiv (by simp)) γ₀
  let D : C →L[ℝ] C := continuousMapApplyCLM A
  let fst : E × C →L[ℝ] E := ContinuousLinearMap.fst ℝ E C
  let snd : E × C →L[ℝ] C := ContinuousLinearMap.snd ℝ E C
  let p₀ : E × C := (x₀, γ₀)
  let P : E × C → E × C := fun p => (fst p, snd p - J (G (snd p)) - K (fst p))
  have hG : ContDiff ℝ ∞ G := continuousMapPostcompose_contDiff f hf
  have hD : HasFDerivAt G D γ₀ :=
    continuousMapPostcompose_hasFDerivAt f (hf.of_le (by simp)) γ₀
  have hNorm : ‖J.comp D‖ < 1 :=
    (J.opNorm_comp_le D).trans_lt ((mul_le_mul
      (continuousCurveIntegral_opNorm_le hab t₀) (continuousMapApplyCLM_opNorm_le A)
      (norm_nonneg D) (sub_nonneg.mpr hab)).trans_lt hSmall)
  obtain ⟨U, hU⟩ := isUnit_one_sub_of_norm_lt_one (x := J.comp D) hNorm
  let L : (E × C) ≃L[ℝ] (E × C) :=
    (ContinuousLinearEquiv.refl ℝ E).skewProd (ContinuousLinearEquiv.ofUnit U) (-K)
  have hPSmooth : ContDiff ℝ ∞ P := fst.contDiff.prodMk
    ((snd.contDiff.sub (J.contDiff.comp (hG.comp snd.contDiff))).sub
      (K.contDiff.comp fst.contDiff))
  have hP : HasFDerivAt P (L : (E × C) →L[ℝ] (E × C)) p₀ := by
    have hLinear : fst.prod (snd - J.comp (D.comp snd) - K.comp fst) =
        (L : (E × C) →L[ℝ] (E × C)) := by
      apply ContinuousLinearMap.ext
      intro p
      have hU' : (ContinuousLinearEquiv.ofUnit U) p.2 = (1 - J.comp D) p.2 :=
        congrArg (fun T : C →L[ℝ] C => T p.2) hU
      simp [L, ContinuousLinearEquiv.skewProd_apply, fst, snd, hU', sub_eq_add_neg]
    rw [← hLinear]
    have hG' : HasFDerivAt (G ∘ snd) (D.comp snd) p₀ := hD.comp p₀ snd.hasFDerivAt
    have hJ' : HasFDerivAt (J ∘ G ∘ snd) (J.comp (D.comp snd)) p₀ :=
      J.hasFDerivAt.comp p₀ hG'
    have hK' : HasFDerivAt (K ∘ fst) (K.comp fst) p₀ := K.hasFDerivAt.comp p₀ fst.hasFDerivAt
    exact fst.hasFDerivAt.prodMk ((snd.hasFDerivAt.sub hJ').sub hK')
  have hP₀ : P (x₀, γ₀) = (x₀, 0) := by
    refine Prod.ext ?_ ?_
    · rfl
    change γ₀ - J (G γ₀) - K x₀ = 0
    calc
      _ = (K x₀ + J (G γ₀)) - J (G γ₀) - K x₀ :=
        congrArg (fun u => u - J (G γ₀) - K x₀) h₀
      _ = 0 := by abel
  have hSmoothAt := hPSmooth.contDiffAt (x := p₀)
  let e := hSmoothAt.toOpenPartialHomeomorph P hP (by simp)
  let inv := e.symm
  have hTarget : P p₀ ∈ e.target := hSmoothAt.image_mem_toOpenPartialHomeomorph_target hP (by simp)
  have hSource : p₀ ∈ e.source := hSmoothAt.mem_toOpenPartialHomeomorph_source hP (by simp)
  let i : E → E × C := fun x => (x, 0)
  have hi : ContDiff ℝ ∞ i := contDiff_id.prodMk contDiff_const
  have hInit : i x₀ = P p₀ := hP₀.symm
  have hInv₀ : inv (i x₀) = p₀ := by
    rw [hInit]
    exact e.left_inv hSource
  have hUnit : IsUnit (fderiv ℝ P p₀) := by
    rw [hP.fderiv]
    exact ⟨L.toUnit, rfl⟩
  have hUnitNear : ∀ᶠ p in 𝓝 p₀, IsUnit (fderiv ℝ P p) :=
    (hPSmooth.continuous_fderiv (by simp)).continuousAt.eventually (Units.isOpen.eventually_mem hUnit)
  have hInvT : Tendsto inv (𝓝 (i x₀)) (𝓝 p₀) := by
    rw [hInit]
    have hVal : e.symm (P p₀) = p₀ := e.left_inv hSource
    simpa only [hVal] using (e.continuousAt_symm hTarget).tendsto
  have hInv : ∀ᶠ y in 𝓝 (i x₀), ContDiffAt ℝ ∞ inv y := by
    have hTargetNear : e.target ∈ 𝓝 (i x₀) := hInit ▸ e.open_target.mem_nhds hTarget
    filter_upwards [hTargetNear, hInvT.eventually hUnitNear] with y hy hu
    obtain ⟨U', hU'⟩ := hu
    apply e.contDiffAt_symm hy (f₀' := ContinuousLinearEquiv.ofUnit U')
    · change HasFDerivAt P (↑U' : (E × C) →L[ℝ] (E × C)) (inv y)
      rw [hU']
      exact (hPSmooth.differentiable (by simp) (inv y)).hasFDerivAt
    · exact hPSmooth.contDiffAt
  have hRight : ∀ᶠ p in 𝓝 (i x₀), P (inv p) = p := by
    rw [hInit]
    exact e.eventually_right_inverse hTarget
  refine ⟨fun x => (inv (i x)).2, ?_, congrArg Prod.snd hInv₀, ?_⟩
  · filter_upwards [hi.continuous.continuousAt.tendsto.eventually hInv] with x hx
    exact (hx.comp x hi.contDiffAt).snd
  filter_upwards [hi.continuous.continuousAt.tendsto.eventually hRight] with x hx
  have hFirst : (inv (i x)).1 = x := congrArg Prod.fst hx
  have hSecond : (inv (i x)).2 - J (G (inv (i x)).2) - K (inv (i x)).1 = 0 :=
    congrArg Prod.snd hx
  rw [hFirst] at hSecond
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp hSecond)

theorem exists_contDiffAt_curveIntegral_solution (hab : a ≤ b) (t₀ : Icc a b)
    (f : E → E) (hf : ContDiff ℝ ∞ f) (x₀ : E) (γ₀ : C(Icc a b, E))
    (h₀ : γ₀ = ContinuousMap.const (Icc a b) x₀ +
      continuousCurveIntegral hab t₀ (continuousMapPostcompose f hf.continuous γ₀))
    (hSmall : (b - a) * ‖continuousMapPostcompose (fderiv ℝ f)
      (hf.continuous_fderiv (by simp)) γ₀‖ < 1) :
    ∃ γ : E → C(Icc a b, E), ContDiffAt ℝ ∞ γ x₀ ∧ γ x₀ = γ₀ ∧
      ∀ᶠ x in 𝓝 x₀, γ x = ContinuousMap.const (Icc a b) x +
        continuousCurveIntegral hab t₀ (continuousMapPostcompose f hf.continuous (γ x)) := by
  obtain ⟨γ, hγ, h₀, hEq⟩ := exists_curveIntegral_solution_eventually_contDiffAt hab t₀ f hf x₀ γ₀ h₀ hSmall
  exact ⟨γ, hγ.self_of_nhds, h₀, hEq⟩

/-- The integral equation gives the initial condition and the ODE on the
interior of the interval. -/
theorem curveIntegral_solution_eval_initial_hasDerivAt (hab : a ≤ b) (t₀ : Icc a b)
    (f : E → E) (hf : Continuous f) (x : E) (γ : C(Icc a b, E))
    (hEq : γ = ContinuousMap.const (Icc a b) x +
      continuousCurveIntegral hab t₀ (continuousMapPostcompose f hf γ)) :
    γ t₀ = x ∧ ∀ t ∈ Ioo a b, HasDerivAt (fun s => γ (projIcc a b hab s))
      (f (γ (projIcc a b hab t))) t := by
  have hEval (s : Icc a b) : γ s = x +
      continuousCurveIntegral hab t₀ (continuousMapPostcompose f hf γ) s :=
    congrArg (fun g : C(Icc a b, E) => g s) hEq
  refine ⟨?_, fun t ht => ?_⟩
  · rw [hEval, continuousCurveIntegral_apply, intervalIntegral.integral_same, add_zero]
  · have h := continuousCurveIntegral_hasDerivAt hab t₀ (continuousMapPostcompose f hf γ) ht
    exact (h.const_add x).congr_of_eventuallyEq (Eventually.of_forall fun s => hEval (projIcc a b hab s))

set_option maxHeartbeats 1800000 in
/-- A smooth autonomous vector field has a local family of solutions that
depends smoothly on initial data in the space of continuous curves. -/
theorem exists_ode_curve_family_eventually_contDiffAt (f : E → E) (hf : ContDiff ℝ ∞ f) (x₀ : E) :
    ∃ (r : ℝ) (hr : 0 < r) (γ : E → C(Icc (-r) r, E)), (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ γ x) ∧
      ∀ᶠ x in 𝓝 x₀,
        γ x (projIcc (-r) r (by linarith) 0) = x ∧
        ∀ t ∈ Ioo (-r) r, HasDerivAt (fun s => γ x (projIcc (-r) r (by linarith) s))
          (f (γ x (projIcc (-r) r (by linarith) t))) t := by
  have hf₁ : ContDiffAt ℝ 1 f x₀ := (hf.of_le (by simp)).contDiffAt
  obtain ⟨α, hα₀, ε, hε, hα⟩ := hf₁.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hα' : ∀ t ∈ Ioo (-ε) ε, HasDerivAt α (f (α t)) t := by simpa using hα
  let M := ‖fderiv ℝ f x₀‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt α (f (α t)) t ∧ ‖fderiv ℝ f (α t)‖ ≤ M := by
    have hIn := Ioo_mem_nhds (show -ε < 0 by linarith) hε
    have hαc := (hα' 0 ⟨by linarith, hε⟩).continuousAt
    have hc : ContinuousAt (fun t => ‖fderiv ℝ f (α t)‖) 0 :=
      ((hf.continuous_fderiv (by simp)).continuousAt.comp hαc).norm
    have hOpen : ‖fderiv ℝ f (α 0)‖ ∈ Iio M := by
      change ‖fderiv ℝ f (α 0)‖ < M
      rw [hα₀]
      dsimp [M]
      linarith
    filter_upwards [hIn, hc.eventually (isOpen_Iio.eventually_mem hOpen)] with t ht hBound
    exact ⟨hα' t ht, le_of_lt hBound⟩
  obtain ⟨δ, hδ, hBounds⟩ := Metric.eventually_nhds_iff.mp hNear
  let r := min (δ / 2) (1 / (4 * M))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hab : -r ≤ r := by linarith
  have hInside (t : ℝ) (ht : t ∈ Icc (-r) r) : dist t 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  let t₀ : Icc (-r) r := ⟨0, ⟨by linarith, hr.le⟩⟩
  let γ₀ : C(Icc (-r) r, E) :=
    ⟨fun t => α t, (continuousOn_iff_continuous_domRestrict.mp fun t ht =>
      (hBounds (hInside t ht)).1.continuousAt.continuousWithinAt)⟩
  have hEq : γ₀ = ContinuousMap.const (Icc (-r) r) x₀ +
      continuousCurveIntegral hab t₀ (continuousMapPostcompose f hf.continuous γ₀) := by
    apply ContinuousMap.ext
    intro t
    rw [ContinuousMap.add_apply, continuousCurveIntegral_apply]
    change α t = x₀ + ∫ s in (0 : ℝ)..(t : ℝ), f (α (projIcc (-r) r hab s : ℝ))
    have hSub := uIcc_subset_Icc t₀.2 t.2
    have hIntegrand : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ),
        f (α (projIcc (-r) r hab s : ℝ)) = f (α s) := fun s hs => by
      exact congrArg (fun u : ℝ => f (α u)) (congrArg Subtype.val (projIcc_of_mem hab (hSub hs)))
    have hFc : ContinuousOn (f ∘ α) (uIcc (0 : ℝ) (t : ℝ)) :=
      hf.continuous.comp_continuousOn fun s hs => (hBounds (hInside s (hSub hs))).1.continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_congr hIntegrand,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => (hBounds (hInside s (hSub hs))).1) hFc.intervalIntegrable, hα₀]
    abel
  have hA : ‖continuousMapPostcompose (fderiv ℝ f) (hf.continuous_fderiv (by simp)) γ₀‖ ≤ M :=
    (ContinuousMap.norm_le _ hM.le).mpr fun t => (hBounds (hInside t t.2)).2
  have hSmall : (r - -r) * ‖continuousMapPostcompose (fderiv ℝ f)
      (hf.continuous_fderiv (by simp)) γ₀‖ < 1 := by
    have hLength := mul_le_mul_of_nonneg_right (min_le_right (δ / 2) (1 / (4 * M))) hM.le
    have hScale : (1 / (4 * M)) * M = 1 / 4 := by field_simp
    rw [hScale] at hLength
    refine (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hab)).trans_lt ?_
    linarith
  obtain ⟨γ, hγ, _, hγEq⟩ := exists_curveIntegral_solution_eventually_contDiffAt hab t₀ f hf x₀ γ₀ hEq hSmall
  refine ⟨r, hr, γ, hγ, ?_⟩
  filter_upwards [hγEq] with x hx
  have h := curveIntegral_solution_eval_initial_hasDerivAt hab t₀ f hf.continuous x (γ x) hx
  have ht : projIcc (-r) r hab 0 = t₀ := projIcc_of_mem hab t₀.2
  exact ⟨by rw [ht]; exact h.1, h.2⟩

theorem exists_contDiffAt_ode_curve_family (f : E → E) (hf : ContDiff ℝ ∞ f) (x₀ : E) :
    ∃ (r : ℝ) (hr : 0 < r) (γ : E → C(Icc (-r) r, E)), ContDiffAt ℝ ∞ γ x₀ ∧
      ∀ᶠ x in 𝓝 x₀,
        γ x (projIcc (-r) r (by linarith) 0) = x ∧
        ∀ t ∈ Ioo (-r) r, HasDerivAt (fun s => γ x (projIcc (-r) r (by linarith) s))
          (f (γ x (projIcc (-r) r (by linarith) t))) t := by
  obtain ⟨r, hr, γ, hγ, hOde⟩ := exists_ode_curve_family_eventually_contDiffAt f hf x₀
  exact ⟨r, hr, γ, hγ.self_of_nhds, hOde⟩

end

end Uniruledness.AbelianCover
