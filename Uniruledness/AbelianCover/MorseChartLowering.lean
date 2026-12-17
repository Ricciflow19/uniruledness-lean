import Uniruledness.AbelianCover.LoweredQuadraticMorseModel
import Uniruledness.AbelianCover.MorseRegularityParameterStability

/-! The controlled lowering in a quadratic chart glues smoothly
to the original height and creates no other critical point. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

/-- The weighted radial cutoff sublevel in the model space
is compact and bounds both coordinates. -/
theorem isCompact_morseSublevelRadiusSq_le (r : ℝ) :
    IsCompact {z : E × V | morseSublevelRadiusSq z ≤ r} := by
  apply (isCompact_closedBall (0 : E × V) (Real.sqrt r)).of_isClosed_subset
    (isClosed_le contDiff_morseSublevelRadiusSq.continuous continuous_const)
  intro z hz
  change ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2 ≤ r at hz
  apply mem_closedBall_zero_iff.mpr
  apply norm_prod_le_iff.mpr
  constructor <;> apply Real.le_sqrt_of_sq_le <;> nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]

/-- The chart image supporting the lowering. -/
def morseChartLoweringDisk (c : OpenPartialHomeomorph M (E × V)) (r : ℝ) : Set M :=
  c.symm '' {z | morseSublevelRadiusSq z ≤ r}

omit [T2Space M] in
theorem isCompact_morseChartLoweringDisk (c : OpenPartialHomeomorph M (E × V)) {r : ℝ}
    (hr : {z | morseSublevelRadiusSq z ≤ r} ⊆ c.target) :
    IsCompact (morseChartLoweringDisk c r) :=
  (isCompact_morseSublevelRadiusSq_le r).image_of_continuousOn (c.continuousOn_symm.mono hr)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [T2Space M] in
theorem morseChartLoweringDisk_subset_source (c : OpenPartialHomeomorph M (E × V)) {r : ℝ}
    (hr : {z | morseSublevelRadiusSq z ≤ r} ⊆ c.target) :
    morseChartLoweringDisk c r ⊆ c.source := by
  rintro _ ⟨z, hz, rfl⟩
  exact c.map_target (hr hz)

/-- Lower the height in a chart by a radial cutoff extended by
zero off the chart. -/
def morseChartLoweredHeight (f : M → ℝ) (c : OpenPartialHomeomorph M (E × V))
    (μ : ℝ → ℝ) (x : M) : ℝ := by
  classical
  exact f x - if x ∈ c.source then μ (morseSublevelRadiusSq (c x)) else 0

set_option maxHeartbeats 5800000 in
/-- The modified height is smooth, agrees with the original
height and its derivative off the compact support, and has
exactly the original chart center as its critical point in the chart. -/
theorem morseChartLoweredHeight_spec {f : M → ℝ}
    (hf : ContMDiff (Model F) (Model ℝ) ∞ f) (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (Model F) (Model (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (Model (E × V)) (Model F) ∞ c.symm c.target)
    {p : M} (hp : p ∈ c.source) (h₀ : c p = 0)
    (hQ : ∀ x ∈ c.source, f x = f p + quadraticMorseFunction (c x))
    {r : ℝ} (hr : {z | morseSublevelRadiusSq z ≤ r} ⊆ c.target)
    {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ) (hSupp : ∀ s, r ≤ s → μ s = 0)
    (hμ' : ∀ s, -1 < deriv μ s ∧ deriv μ s ≤ 0) :
    let g := morseChartLoweredHeight f c μ
    ContMDiff (Model F) (Model ℝ) ∞ g ∧
      (∀ x ∈ c.source, g x = f p + loweredQuadraticMorse μ (c x)) ∧
      (∀ x ∈ c.source, mfderiv (Model F) (Model ℝ) g x = 0 ↔ x = p) ∧
      ∀ x ∉ morseChartLoweringDisk c r, g x = f x ∧
        mfderiv (Model F) (Model ℝ) g x = mfderiv (Model F) (Model ℝ) f x := by
  classical
  let K := morseChartLoweringDisk c r
  let δ (x : M) := if x ∈ c.source then μ (morseSublevelRadiusSq (c x)) else 0
  let g := morseChartLoweredHeight f c μ
  have hK : IsClosed K := (isCompact_morseChartLoweringDisk c hr).isClosed
  have hD₀ (x : M) (hx : x ∉ K) : δ x = 0 := by
    by_cases hs : x ∈ c.source
    · have hr' : r ≤ morseSublevelRadiusSq (c x) := le_of_not_ge
        (fun h => hx ⟨c x, h, c.left_inv hs⟩)
      simp [δ, hs, hSupp _ hr']
    · simp [δ, hs]
  have hDS : tsupport δ ⊆ c.source :=
    (closure_minimal (show support δ ⊆ K from fun x hx => not_not.mp (fun hn => hx (hD₀ x hn))) hK).trans
      (morseChartLoweringDisk_subset_source c hr)
  have hδ : ContMDiff (Model F) (Model ℝ) ∞ δ := by
    apply contMDiff_of_tsupport
    intro x hx
    have hx' := hDS hx
    have hBase : ContMDiffAt (Model F) (Model ℝ) ∞ (fun y => μ (morseSublevelRadiusSq (c y))) x :=
      (hμ.comp contDiff_morseSublevelRadiusSq).contMDiff.contMDiffAt.comp x
        (hc.contMDiffAt (c.open_source.mem_nhds hx'))
    apply hBase.congr_of_eventuallyEq
    filter_upwards [c.open_source.eventually_mem hx'] with y hy
    exact ite_eq_left hy
  have hg : ContMDiff (Model F) (Model ℝ) ∞ g := hf.sub hδ
  have hGerm (x : M) (hx : x ∈ c.source) : g x = f p + loweredQuadraticMorse μ (c x) := by
    change f x - δ x = _
    rw [hQ x hx, show δ x = μ (morseSublevelRadiusSq (c x)) from ite_eq_left hx]
    unfold loweredQuadraticMorse
    ring
  refine ⟨hg, hGerm, ?_, ?_⟩
  · intro x hx
    change mfderiv (Model F) (Model ℝ) g x = 0 ↔ x = p
    have he : (g ∘ c.symm) =ᶠ[𝓝 (c x)] fun z => f p + loweredQuadraticMorse μ z := by
      filter_upwards [c.open_target.eventually_mem (c.map_source hx)] with z hz
      change g (c.symm z) = f p + loweredQuadraticMorse μ z
      rw [hGerm _ (c.map_target hz), c.right_inv hz]
    rw [← fderiv_smooth_openChart_eq_zero_iff_mfderiv_eq_zero hg c hc hci hx, he.fderiv_eq,
      fderiv_const_add, fderiv_loweredQuadraticMorse_eq_zero_iff (hμ.differentiable (by simp)) hμ']
    exact ⟨fun h => c.injOn hx hp (h.trans h₀.symm), fun h => h ▸ h₀⟩
  · intro x hx
    have he : g =ᶠ[𝓝 x] f := by
      filter_upwards [hK.isOpen_compl.eventually_mem hx] with y hy
      change f y - δ y = f y
      rw [hD₀ y hy, sub_zero]
    exact ⟨he.eq_of_nhds, he.mfderiv_eq⟩

end

end Uniruledness.AbelianCover
