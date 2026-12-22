import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Uniruledness.AbelianCover.SmoothODEJointFlow

/-! The smooth solution family for a vector field defined near its initial point. -/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map smooth near a point of a finite-dimensional domain has a globally
smooth extension agreeing with it near that point. -/
theorem exists_smooth_map_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x₀ : E)
    (hf : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ f x) :
    ∃ G : E → F, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 x₀] f := by
  obtain ⟨δ, hδ, hNear⟩ := Metric.eventually_nhds_iff.mp hf
  let β : ContDiffBump x₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let G : E → F := fun x => β x • f x
  refine ⟨G, contDiff_iff_contDiffAt.mpr fun x => ?_, ?_⟩
  · by_cases hx : dist x x₀ < δ
    · exact β.contDiffAt.smul (hNear hx)
    · have hdist : β.rOut < dist x x₀ := by dsimp [β]; linarith [le_of_not_gt hx]
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      have h := (continuous_id.dist continuous_const).continuousAt.eventually
        (isOpen_Ioi.eventually_mem hdist)
      filter_upwards [h] with y hy
      have hβ : β y = 0 := by
        have : y ∉ Function.support β := by
          rw [β.support_eq, mem_ball]
          exact not_lt_of_ge (le_of_lt hy)
        exact Function.notMem_support.mp this
      change β y • f y = 0
      rw [hβ, zero_smul]
  · filter_upwards [β.eventuallyEq_one] with x hx
    change β x • f x = f x
    exact (congrArg (fun c : ℝ => c • f x) hx).trans (one_smul ℝ (f x))

theorem exists_smooth_vectorField_eventuallyEq (f : E → E) (x₀ : E)
    (hf : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ f x) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝 x₀] f :=
  exists_smooth_map_eventuallyEq f x₀ hf

set_option maxHeartbeats 900000 in
/-- For a locally smooth finite-dimensional autonomous vector field, its
local integral curves depend smoothly on the initial data in the uniform norm. -/
theorem exists_contDiffAt_local_ode_curve_family (f : E → E) (x₀ : E)
    (hf : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ f x) :
    ∃ (r : ℝ) (hr : 0 < r) (γ : E → C(Icc (-r) r, E)), ContDiffAt ℝ ∞ γ x₀ ∧
      ∀ᶠ p in 𝓝 x₀ ×ˢ 𝓝 (0 : ℝ),
        γ p.1 (projIcc (-r) r (by linarith) 0) = p.1 ∧
        HasDerivAt (fun s => γ p.1 (projIcc (-r) r (by linarith) s))
          (f (γ p.1 (projIcc (-r) r (by linarith) p.2))) p.2 := by
  obtain ⟨F, hF, hAgree⟩ := exists_smooth_vectorField_eventuallyEq f x₀ hf
  obtain ⟨r, hr, γ, hγ, hOde⟩ := exists_contDiffAt_ode_curve_family F hF x₀
  let q := projIcc (-r) r (by linarith)
  let eval : E × ℝ → E := fun p => γ p.1 (q p.2)
  have hQ : Continuous q := continuous_projIcc
  have hEval : ContinuousAt eval (x₀, 0) := continuous_eval.continuousAt.comp
    ((hγ.continuousAt.comp continuousAt_fst).prodMk
      (hQ.continuousAt.comp continuousAt_snd))
  have hEval₀ : eval (x₀, 0) = x₀ := hOde.self_of_nhds.1
  have hNear : ∀ᶠ p in 𝓝 x₀ ×ˢ 𝓝 (0 : ℝ), F (eval p) = f (eval p) := by
    rw [← nhds_prod_eq]
    have hT : Tendsto eval (𝓝 (x₀, 0)) (𝓝 x₀) := by simpa only [hEval₀] using hEval.tendsto
    exact hT.eventually hAgree
  have hTime := Ioo_mem_nhds (show -r < 0 by linarith) hr
  refine ⟨r, hr, γ, hγ, ?_⟩
  filter_upwards [hOde.prod_mk hTime, hNear] with p hp hEq
  exact ⟨hp.1.1, hEq ▸ hp.1.2 _ hp.2⟩

/-- A vector field smooth near the initial point has a local flow jointly
smooth in time and the initial data on a neighborhood of time zero. -/
theorem exists_local_ode_joint_flow_eventually_contDiffAt (f : E → E) (x₀ : E)
    (hf : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ f x) :
    ∃ φ : E × ℝ → E, (∀ᶠ p in 𝓝 (x₀, 0), ContDiffAt ℝ ∞ φ p) ∧
      ∀ᶠ p in 𝓝 x₀ ×ˢ 𝓝 (0 : ℝ), φ (p.1, 0) = p.1 ∧
        HasDerivAt (fun s => φ (p.1, s)) (f (φ p)) p.2 := by
  obtain ⟨F, hF, hAgree⟩ := exists_smooth_vectorField_eventuallyEq f x₀ hf
  obtain ⟨φ, hφ, hOde⟩ := exists_ode_joint_flow_eventually_contDiffAt F hF x₀
  rw [← nhds_prod_eq] at hOde ⊢
  have hφ₀ : φ (x₀, 0) = x₀ := hOde.self_of_nhds.1
  have hT : Tendsto φ (𝓝 (x₀, 0)) (𝓝 x₀) := by
    simpa only [hφ₀] using hφ.self_of_nhds.continuousAt.tendsto
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hOde, hT.eventually hAgree] with p hp hEq
  exact ⟨hp.1, hEq ▸ hp.2⟩

theorem exists_contDiffAt_local_ode_joint_flow (f : E → E) (x₀ : E)
    (hf : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ f x) :
    ∃ φ : E × ℝ → E, ContDiffAt ℝ ∞ φ (x₀, 0) ∧
      ∀ᶠ p in 𝓝 x₀ ×ˢ 𝓝 (0 : ℝ), φ (p.1, 0) = p.1 ∧
        HasDerivAt (fun s => φ (p.1, s)) (f (φ p)) p.2 := by
  obtain ⟨φ, hφ, hOde⟩ := exists_local_ode_joint_flow_eventually_contDiffAt f x₀ hf
  exact ⟨φ, hφ.self_of_nhds, hOde⟩

end

end Uniruledness.AbelianCover
