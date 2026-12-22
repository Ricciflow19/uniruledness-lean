import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Extending local smooth tests and positive densities near compact supports
-/

namespace Uniruledness.AbelianCover

open Filter Set Function
open scoped ContDiff Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth function supported on a compact subset of its open
domain extends by zero without losing differentiability. -/
theorem contDiff_indicator_on_compactSubset {u : E → F} {U K : Set E} {n : ℕ∞ω}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hu : ContDiffOn ℝ n u U)
    (hZero : ∀ x ∈ U, x ∉ K → u x = 0) :
    ContDiff ℝ n (U.indicator u) ∧ HasCompactSupport (U.indicator u) := by
  classical
  have hSupp : support (U.indicator u) ⊆ K := by
    intro x hx
    by_contra h
    apply hx
    by_cases hU' : x ∈ U
    · rw [indicator_of_mem hU', hZero x hU' h]
    · rw [indicator_of_notMem hU']
  have hTop : tsupport (U.indicator u) ⊆ K := closure_minimal hSupp hK.isClosed
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, hK.of_isClosed_subset isClosed_closure hTop⟩
  by_cases hx : x ∈ U
  · apply (hu.contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq
    filter_upwards [hU.eventually_mem hx] with y hy
    exact indicator_of_mem hy _
  · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [hK.isClosed.isOpen_compl.eventually_mem (fun h => hx (hKU h))] with y hy
    exact notMem_support.mp (fun h => hy (hSupp h))

variable [FiniteDimensional ℝ E]

/-- A positive local reference density can be extended near a compact
set to a globally smooth density bounded above and away from zero. -/
theorem exists_boundedPositiveDensity_eq_near_compact {m : E → ℝ} {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hm : ContDiffOn ℝ 2 m U) (hm₀ : ∀ x ∈ U, 0 < m x) :
    ∃ (m' : E → ℝ) (a b : ℝ), ContDiff ℝ 2 m' ∧ 0 < a ∧ a ≤ 1 ∧ 1 ≤ b ∧
      (∀ x, a ≤ m' x ∧ m' x ≤ b) ∧ ∀ x ∈ K, m =ᶠ[𝓝 x] m' := by
  obtain ⟨V, hV, hKV, hVU, hVC⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨W, hW, hVW, hWU, hWC⟩ := exists_open_between_and_isCompact_closure hVC hU hVU
  obtain ⟨χ, hχ, _, hSupp, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 2) hW isClosed_closure hVW
  let f (x : E) := χ x * Real.log (m x)
  have hf : ContDiffOn ℝ 2 f U :=
    hχ.contDiffOn.mul (hm.log (fun x hx => (hm₀ x hx).ne'))
  have hZ (x : E) (_ : x ∈ U) (hx : x ∉ closure W) : f x = 0 := by
    have hχ0 : χ x = 0 := by
      apply notMem_support.mp
      rw [hSupp]
      exact fun h => hx (subset_closure h)
    exact show χ x * Real.log (m x) = 0 by rw [hχ0, zero_mul]
  obtain ⟨hSmooth, hCompact⟩ := contDiff_indicator_on_compactSubset hU hWC hWU hf hZ
  let l := U.indicator f
  let m' := Real.exp ∘ l
  obtain ⟨B, hB⟩ := hCompact.isCompact.exists_bound_of_continuousOn hSmooth.continuous.continuousOn
  let C := max B 0
  have hBound (x : E) : ‖l x‖ ≤ C := by
    by_cases hx : x ∈ tsupport l
    · exact (hB x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨m', Real.exp (-C), Real.exp C, Real.contDiff_exp.comp hSmooth, Real.exp_pos _,
    ?_, ?_, ?_, ?_⟩
  · rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr hC)
  · rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hC
  · intro x
    have h := abs_le.mp (Real.norm_eq_abs (l x) ▸ hBound x)
    exact ⟨Real.exp_le_exp.mpr h.1, Real.exp_le_exp.mpr h.2⟩
  · intro x hx
    filter_upwards [hV.eventually_mem (hKV hx)] with y hy
    have hY := hVU (subset_closure hy)
    change m y = Real.exp (U.indicator f y)
    rw [indicator_of_mem hY]
    change m y = Real.exp (χ y * Real.log (m y))
    rw [(hOne y).mp (subset_closure hy), one_mul, Real.exp_log (hm₀ y hY)]

end

end Uniruledness.AbelianCover
