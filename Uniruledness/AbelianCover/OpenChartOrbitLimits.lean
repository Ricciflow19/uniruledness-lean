import Uniruledness.AbelianCover.OpenChartFlowAgreement
import Uniruledness.AbelianCover.GradientOrbitLimitTransport

/-! Native orbit limits persist through the retained parts
of the smooth splice. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

/-- An open chart preserves and reflects convergence of an
eventually contained trajectory. -/
theorem tendsto_iff_of_eventually_openChart_eq
    {M N α : Type*} [TopologicalSpace M] [TopologicalSpace N] {s : Filter α}
    (e : OpenPartialHomeomorph M N) (γ : α → M) (δ : α → N)
    {p : M} (hp : p ∈ e.source)
    (hSource : ∀ᶠ t in s, γ t ∈ e.source)
    (hEq : ∀ᶠ t in s, δ t = e (γ t)) :
    Tendsto δ s (𝓝 (e p)) ↔ Tendsto γ s (𝓝 p) := by
  constructor
  · intro h
    have hCont := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source hp))
    have h' := hCont.tendsto.comp h
    rw [e.left_inv hp] at h'
    refine h'.congr' ?_
    filter_upwards [hSource, hEq] with t ht he
    change e.symm (δ t) = γ t
    rw [he, e.left_inv ht]
  · intro h
    have hCont := e.continuousOn.continuousAt (e.open_source.mem_nhds hp)
    exact (hCont.tendsto.comp h).congr' (hEq.mono fun _ he => he.symm)

/-- A finite shift of a trajectory preserves and reflects its limit
in either time direction. -/
theorem tendsto_orbit_iff_shifted {M : Type*} [TopologicalSpace M]
    (Φ : M × ℝ → M) (hZero : ∀ x, Φ (x, 0) = x)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (L : Filter ℝ) (hShift : ∀ s : ℝ, Tendsto (fun t => s + t) L L)
    (x p : M) (s : ℝ) :
    (Tendsto (fun t => Φ (Φ (x, s), t)) L (𝓝 p)) ↔ Tendsto (fun t => Φ (x, t)) L (𝓝 p) := by
  have hShifted (x : M) (s : ℝ) (h : Tendsto (fun t => Φ (x, t)) L (𝓝 p)) :
      Tendsto (fun t => Φ (Φ (x, s), t)) L (𝓝 p) :=
    (h.comp (hShift s)).congr (fun t => hAdd x s t)
  constructor
  · intro h
    have h' := hShifted (Φ (x, s)) (-s) h
    rwa [← hAdd, add_neg_cancel, hZero] at h'
  · exact hShifted x s

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {D E M N : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold (J D) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold (J E) ∞ N] [T2Space N]

set_option maxHeartbeats 6500000 in
/-- A backward limit in the retained region is preserved and reflected by
the spliced flow. -/
theorem tendsto_splicedFlow_atBot_iff_native_below_cut
    {f : M → ℝ} {g : N → ℝ} (hf : ContMDiff (J D) R ∞ f)
    (A : CompactGradientLikeFlow (D := D) f) (B : CompactGradientLikeFlow (D := E) g)
    (e : OpenPartialHomeomorph M N) (he : ContMDiffOn (J D) (J E) ∞ e e.source)
    {b : ℝ} (hSource : f ⁻¹' Iio b ⊆ e.source)
    (hMatch : ∀ x, f x < b → B.field (e x) = openChartPushforwardField (D := D) (E := E) e A.field (e x))
    {x p : M} (hx : f x < b) (hp : p ∈ e.source) :
    (Tendsto (fun t => B.flow (e x, t)) atBot (𝓝 (e p))) ↔
      Tendsto (fun t => A.flow (x, t)) atBot (𝓝 p) := by
  have hMono := monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) A.field A.flow
    A.integral_curve A.nonnegative_height x
  have h₀ : f (A.flow (x, 0)) < b := by rwa [A.flow_zero]
  exact tendsto_iff_of_eventually_openChart_eq e _ _ hp
    ((eventually_le_atBot (0 : ℝ)).mono fun t ht => hSource ((hMono ht).trans_lt h₀))
    ((eventually_le_atBot (0 : ℝ)).mono fun t ht =>
      flow_eq_openChart_backward_below_cut hf A B e he hSource hMatch x hx t ht)

set_option maxHeartbeats 6500000 in
/-- A forward limit in the retained region is preserved and reflected by
the spliced flow. -/
theorem tendsto_splicedFlow_atTop_iff_native_above_cut
    {f : M → ℝ} {g : N → ℝ} (hf : ContMDiff (J D) R ∞ f)
    (A : CompactGradientLikeFlow (D := D) f) (B : CompactGradientLikeFlow (D := E) g)
    (e : OpenPartialHomeomorph M N) (he : ContMDiffOn (J D) (J E) ∞ e e.source)
    {b : ℝ} (hSource : f ⁻¹' Ioi b ⊆ e.source)
    (hMatch : ∀ x, b < f x → B.field (e x) = openChartPushforwardField (D := D) (E := E) e A.field (e x))
    {x p : M} (hx : b < f x) (hp : p ∈ e.source) :
    (Tendsto (fun t => B.flow (e x, t)) atTop (𝓝 (e p))) ↔
      Tendsto (fun t => A.flow (x, t)) atTop (𝓝 p) := by
  have hMono := monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) A.field A.flow
    A.integral_curve A.nonnegative_height x
  have h₀ : b < f (A.flow (x, 0)) := by rwa [A.flow_zero]
  exact tendsto_iff_of_eventually_openChart_eq e _ _ hp
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hSource (h₀.trans_le (hMono ht)))
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht =>
      flow_eq_openChart_forward_above_cut hf A B e he hSource hMatch x hx t ht)

end

end Uniruledness.AbelianCover
