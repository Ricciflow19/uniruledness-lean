import Uniruledness.AbelianCover.FiniteMorseFlowConnectionElimination
import Uniruledness.AbelianCover.SmoothTransverseLevelHitting
import Uniruledness.AbelianCover.MorseGradientStableDisks

/-! A marked negative disk determines the entire intersection
of its stable set with the transverse attaching level. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {F D E M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace F M] [IsManifold (J F) ∞ M]

set_option maxHeartbeats 7500000 in
omit [InnerProductSpace ℝ E] in
/-- If the flow follows a full negative Morse disk, intersects its marked
height transversely, and convergent orbits eventually lie on the negative
axis, then only the marked sphere can converge from that height. -/
theorem tendsto_morseFlow_iff_mem_marked_negative_sphere
    {f : M → ℝ} (hf : ContMDiff (J F) R ∞ f) (A : CompactGradientLikeFlow (D := F) f)
    (c : OpenPartialHomeomorph M (D × E)) {q : M} (hq : q ∈ c.source) (h₀ : c q = 0)
    (hQ : ∀ x ∈ c.source, f x = f q + quadraticMorseFunction (c x))
    {r : ℝ} (hr : 0 < r) (hTarget : ∀ z : D, ‖z‖ ≤ r → (z, (0 : E)) ∈ c.target)
    (hSlope : ∀ x, f x = f q - r ^ 2 → (0 : ℝ) < mfderiv (J F) R f x (A.field x))
    (hAxis : ∀ x, Tendsto (fun t => A.flow (x, t)) atTop (𝓝 q) →
      ∀ᶠ t in atTop, A.flow (x, t) ∈ c.source ∧ (c (A.flow (x, t))).2 = 0)
    (hPath : ∀ z : D, ‖z‖ ≤ r →
      (∀ t ≥ 0, A.flow (c.symm (z, 0), t) = c.symm (Real.exp (-t) • z, 0)) ∧
      Tendsto (fun t => A.flow (c.symm (z, 0), t)) atTop (𝓝 q))
    {x : M} (hx : f x = f q - r ^ 2) :
    (Tendsto (fun t => A.flow (x, t)) atTop (𝓝 q)) ↔
      ∃ z : D, ‖z‖ = r ∧ x = c.symm (z, 0) := by
  constructor
  · intro hLim
    have hc := c.continuousOn.continuousAt (c.open_source.mem_nhds hq)
    have hFst := (continuous_norm.comp continuous_fst).continuousAt.tendsto.comp (hc.tendsto.comp hLim)
    have hNorm : Tendsto (fun t => ‖(c (A.flow (x, t))).1‖) atTop (𝓝 0) := by
      rw [h₀] at hFst
      simpa [Function.comp_def] using hFst
    have hSmall : ∀ᶠ t in atTop, ‖(c (A.flow (x, t))).1‖ < r :=
      hNorm.eventually (Iio_mem_nhds hr)
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((hAxis x hLim).and hSmall)
    let T := max T₀ 0
    have hT : 0 ≤ T := le_max_right _ _
    let y := A.flow (x, T)
    let v := (c y).1
    obtain ⟨⟨hyC, hY₂⟩, hVlt⟩ := hT₀ T (le_max_left _ _)
    have hQinv : c.symm (0 : D × E) = q := h₀ ▸ c.left_inv hq
    have hqT : A.flow (q, T) = q := by
      rw [← hQinv]
      change A.flow (c.symm ((0 : D), (0 : E)), T) = c.symm ((0 : D), (0 : E))
      simpa only [smul_zero] using (hPath 0 (by simpa using hr.le)).1 T hT
    have hv : v ≠ 0 := by
      intro hv₀
      have hChart : c y = c q := (Prod.ext hv₀ hY₂).trans h₀.symm
      have hyq := c.injOn hyC hq hChart
      have hEq : A.flow (x, T) = A.flow (q, T) := hyq.trans hqT.symm
      have hxq := congrArg (fun z => A.flow (z, -T)) hEq
      rw [← A.flow_add, ← A.flow_add, add_neg_cancel, A.flow_zero, A.flow_zero] at hxq
      have hHeight := congrArg f hxq
      rw [hx] at hHeight
      linarith [sq_pos_of_pos hr]
    have hvNorm := norm_pos_iff.mpr hv
    let k := r / ‖v‖
    have hk : 0 < k := div_pos hr hvNorm
    have hk₁ : 1 ≤ k := (le_div_iff₀ hvNorm).mpr (by simpa using hVlt.le)
    let z := k • v
    have hz : ‖z‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
      exact div_mul_cancel₀ _ hvNorm.ne'
    let t := Real.log k
    have ht : 0 ≤ t := Real.log_nonneg hk₁
    have hResp : Real.exp (-t) • z = v := by
      change Real.exp (-Real.log k) • (k • v) = v
      rw [smul_smul, Real.exp_neg, Real.exp_log hk, inv_mul_cancel₀ hk.ne', one_smul]
    let x' := c.symm (z, (0 : E))
    have hx'Y : A.flow (x', t) = y := by
      rw [(hPath z hz.le).1 t ht, hResp]
      exact (Prod.ext rfl hY₂.symm : (v, (0 : E)) = c y) ▸ c.left_inv hyC
    have hX' : A.flow (x', t - T) = x := by
      rw [sub_eq_add_neg, A.flow_add, hx'Y]
      change A.flow (A.flow (x, T), -T) = x
      rw [← A.flow_add, add_neg_cancel, A.flow_zero]
    have hXHeight : f x' = f q - r ^ 2 := by
      have hzT := hTarget z hz.le
      change f (c.symm (z, 0)) = _
      rw [hQ _ (c.map_target hzT), c.right_inv hzT, quadraticMorseFunction, hz]
      simp [sub_eq_add_neg]
    have hMono := monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) A.field A.flow
      A.integral_curve A.nonnegative_height x'
    have hDer := hasDerivAt_height_along_integralCurve f (hf.mdifferentiable (by simp)) A.field (A.integral_curve x') 0
    rw [A.flow_zero] at hDer
    have hTime : t - T = 0 := eq_of_monotone_of_hasDerivAt_ne_zero_of_eq hMono hDer
      (hSlope x' hXHeight).ne' (by rw [hX', A.flow_zero, hXHeight, hx])
    rw [hTime, A.flow_zero] at hX'
    exact ⟨z, hz, hX'.symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact (hPath z hz.le).2

end

end Uniruledness.AbelianCover
