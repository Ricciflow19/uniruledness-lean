import Uniruledness.AbelianCover.SmoothOpenChartVectorField
import Uniruledness.AbelianCover.FiniteMorseFlowConnectionElimination

/-! Orbit comparison under an open piece chart when the
ambient field agrees with the transported native field. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {D E M N : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold (J D) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold (J E) ∞ N] [T2Space N]

set_option maxHeartbeats 7000000 in
omit [T2Space M] in
/-- The transported trajectory is the ambient trajectory throughout
any open time interval on which their vector fields agree. -/
theorem flow_eq_openChart_of_field_agreement_on_time_interval
    {f : M → ℝ} {g : N → ℝ}
    (A : CompactGradientLikeFlow (D := D) f) (B : CompactGradientLikeFlow (D := E) g)
    (e : OpenPartialHomeomorph M N) (he : ContMDiffOn (J D) (J E) ∞ e e.source)
    (x : M) {l u : ℝ} (h₀ : (0 : ℝ) ∈ Ioo l u)
    (hStay : ∀ t ∈ Ioo l u, A.flow (x, t) ∈ e.source)
    (hMatch : ∀ t ∈ Ioo l u, B.field (e (A.flow (x, t))) =
      openChartPushforwardField (D := D) (E := E) e A.field (e (A.flow (x, t)))) :
    ∀ t ∈ Ioo l u, B.flow (e x, t) = e (A.flow (x, t)) := by
  let γ (t : ℝ) := e (A.flow (x, t))
  have hγ : IsMIntegralCurveOn (I := J E) γ B.field (Ioo l u) := by
    intro t ht
    have hNative := A.integral_curve x t
    have hChart := (he.contMDiffAt (e.open_source.mem_nhds (hStay t ht))).mdifferentiableAt (by simp)
    have hDer := hChart.hasMFDerivAt.comp t hNative
    apply HasMFDerivAt.hasMFDerivWithinAt
    apply hDer.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro s
    let r : ℝ := s
    let v : D := A.field (A.flow (x, t))
    let w : E := B.field (e (A.flow (x, t)))
    let L : D →L[ℝ] E := mfderiv (J D) (J E) e (A.flow (x, t))
    change L (r • v) = r • w
    have hW : w = L v := (hMatch t ht).trans
      (openChartPushforwardField_apply_source e A.field (hStay t ht))
    exact (map_smul L r v).trans (congrArg (r • ·) hW.symm)
  have hInit : B.flow (e x, 0) = γ 0 := by
    change B.flow (e x, 0) = e (A.flow (x, 0))
    rw [A.flow_zero, B.flow_zero]
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h₀
    (B.smooth_field.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) ((B.integral_curve _).isMIntegralCurveOn _) hγ hInit

set_option maxHeartbeats 7800000 in
/-- In a region below the cutoff where the ambient field equals the
transported field, all backward trajectories agree. -/
theorem flow_eq_openChart_backward_below_cut
    {f : M → ℝ} {g : N → ℝ} (hf : ContMDiff (J D) R ∞ f)
    (A : CompactGradientLikeFlow (D := D) f) (B : CompactGradientLikeFlow (D := E) g)
    (e : OpenPartialHomeomorph M N) (he : ContMDiffOn (J D) (J E) ∞ e e.source)
    {b : ℝ} (hSource : f ⁻¹' Iio b ⊆ e.source)
    (hMatch : ∀ x, f x < b → B.field (e x) = openChartPushforwardField (D := D) (E := E) e A.field (e x))
    (x : M) (hx : f x < b) :
    ∀ t ≤ 0, B.flow (e x, t) = e (A.flow (x, t)) := by
  have hMono := monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) A.field A.flow
    A.integral_curve A.nonnegative_height x
  have hCont : Continuous (fun t => f (A.flow (x, t))) :=
    hf.continuous.comp (A.smooth_flow.continuous.comp (continuous_const.prodMk continuous_id))
  have hAt : f (A.flow (x, 0)) < b := by rwa [A.flow_zero]
  have hNear : (fun t => f (A.flow (x, t))) ⁻¹' Iio b ∈ 𝓝 (0 : ℝ) :=
    (isOpen_Iio.preimage hCont).mem_nhds hAt
  obtain ⟨l, u, hI, hIn⟩ := mem_nhds_iff_exists_Ioo_subset.mp hNear
  intro t ht
  have hOK (s : ℝ) (hs : s ∈ Ioo (t - 1) u) : f (A.flow (x, s)) < b := by
    by_cases hs₀ : s ≤ 0
    · exact (hMono hs₀).trans_lt hAt
    · exact hIn ⟨hI.1.trans (lt_of_not_ge hs₀), hs.2⟩
  exact flow_eq_openChart_of_field_agreement_on_time_interval A B e he x
    ⟨by linarith, hI.2⟩ (fun s hs => hSource (hOK s hs)) (fun s hs => hMatch _ (hOK s hs))
    t ⟨sub_lt_self _ zero_lt_one, ht.trans_lt hI.2⟩

set_option maxHeartbeats 7800000 in
/-- The analogous agreement above the cutoff holds for every
forward time. -/
theorem flow_eq_openChart_forward_above_cut
    {f : M → ℝ} {g : N → ℝ} (hf : ContMDiff (J D) R ∞ f)
    (A : CompactGradientLikeFlow (D := D) f) (B : CompactGradientLikeFlow (D := E) g)
    (e : OpenPartialHomeomorph M N) (he : ContMDiffOn (J D) (J E) ∞ e e.source)
    {b : ℝ} (hSource : f ⁻¹' Ioi b ⊆ e.source)
    (hMatch : ∀ x, b < f x → B.field (e x) = openChartPushforwardField (D := D) (E := E) e A.field (e x))
    (x : M) (hx : b < f x) :
    ∀ t ≥ 0, B.flow (e x, t) = e (A.flow (x, t)) := by
  have hMono := monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) A.field A.flow
    A.integral_curve A.nonnegative_height x
  have hCont : Continuous (fun t => f (A.flow (x, t))) :=
    hf.continuous.comp (A.smooth_flow.continuous.comp (continuous_const.prodMk continuous_id))
  have hAt : b < f (A.flow (x, 0)) := by rwa [A.flow_zero]
  have hNear : (fun t => f (A.flow (x, t))) ⁻¹' Ioi b ∈ 𝓝 (0 : ℝ) :=
    (isOpen_Ioi.preimage hCont).mem_nhds hAt
  obtain ⟨l, u, hI, hIn⟩ := mem_nhds_iff_exists_Ioo_subset.mp hNear
  intro t ht
  have hOK (s : ℝ) (hs : s ∈ Ioo l (t + 1)) : b < f (A.flow (x, s)) := by
    by_cases hs₀ : 0 ≤ s
    · exact hAt.trans_le (hMono hs₀)
    · exact hIn ⟨hs.1, (lt_of_not_ge hs₀).trans hI.2⟩
  exact flow_eq_openChart_of_field_agreement_on_time_interval A B e he x
    ⟨hI.1, by linarith⟩ (fun s hs => hSource (hOK s hs)) (fun s hs => hMatch _ (hOK s hs))
    t ⟨hI.1.trans_le ht, lt_add_of_pos_right _ zero_lt_one⟩

end

end Uniruledness.AbelianCover
