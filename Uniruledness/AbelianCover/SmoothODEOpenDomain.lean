import Uniruledness.AbelianCover.CompactSupportChartExtension
import Uniruledness.AbelianCover.SmoothODEJointFlow

/-! A jointly smooth local flow for a vector field defined on an open chart. -/

namespace Uniruledness.AbelianCover

open Filter Function Set
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth vector field on an open domain agrees near each point
with a globally smooth compactly supported vector field. -/
theorem exists_smoothVectorField_extension_near {f : E → E} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (x : E) (hx : x ∈ U) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ f =ᶠ[𝓝 x] g := by
  have hK : IsCompact ({x} : Set E) := isCompact_singleton
  have hKU : ({x} : Set E) ⊆ U := singleton_subset_iff.mpr hx
  obtain ⟨V, hV, hxV, hVU, hVC⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨W, hW, hVW, hWU, hWC⟩ := exists_open_between_and_isCompact_closure hVC hU hVU
  obtain ⟨χ, hχ, _, hSupp, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hW isClosed_closure hVW
  let F (y : E) := χ y • f y
  have hF : ContDiffOn ℝ ∞ F U := hχ.contDiffOn.smul hf
  have hZero (y : E) (_ : y ∈ U) (hy : y ∉ closure W) : F y = 0 := by
    have hχ₀ : χ y = 0 := notMem_support.mp (hSupp.symm ▸ fun hyW => hy (subset_closure hyW))
    exact show χ y • f y = 0 by rw [hχ₀, zero_smul]
  obtain ⟨hG, hComp⟩ := contDiff_indicator_on_compactSubset hU hWC hWU hF hZero
  refine ⟨U.indicator F, hG, hComp, ?_⟩
  filter_upwards [hV.eventually_mem (hxV (mem_singleton x))] with y hy
  have hyC := subset_closure hy
  have hY := hVU hyC
  rw [indicator_of_mem hY]
  change f y = χ y • f y
  rw [(hOne y).mp hyC, one_smul]

/-- A smooth local flow on an open set, on a product neighborhood of
the initial point and time zero, stays in the open set. -/
theorem exists_smoothODEFlowOn_open {f : E → E} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (x : E) (hx : x ∈ U) :
    ∃ φ : E × ℝ → E, (∀ᶠ z in 𝓝 (x, (0 : ℝ)), ContDiffAt ℝ ∞ φ z) ∧
      ∀ᶠ z in 𝓝 (x, (0 : ℝ)), φ (z.1, 0) = z.1 ∧ φ z ∈ U ∧
        HasDerivAt (fun t => φ (z.1, t)) (f (φ z)) z.2 := by
  obtain ⟨g, hg, _, hEq⟩ := exists_smoothVectorField_extension_near hU hf x hx
  obtain ⟨φ, hφ, hODE⟩ := exists_ode_joint_flow_eventually_contDiffAt g hg x
  rw [← nhds_prod_eq] at hODE
  have hφ₀ : φ (x, 0) = x := hODE.self_of_nhds.1
  have hT : Tendsto φ (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
    have h := hφ.self_of_nhds.continuousAt.tendsto
    rwa [hφ₀] at h
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hODE, hT.eventually hEq, hT.eventually (hU.eventually_mem hx)] with z hO hE hZ
  exact ⟨hO.1, hZ, hE.symm ▸ hO.2⟩

end

end Uniruledness.AbelianCover
