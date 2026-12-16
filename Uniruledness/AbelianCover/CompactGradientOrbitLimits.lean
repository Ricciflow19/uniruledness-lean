import Uniruledness.AbelianCover.GradientFlowAgreementOnHeightIntervals
import Mathlib.Topology.Order.MonotoneConvergence

/-! A compactly trapped gradient-like orbit can only
accumulate at points where the height slope vanishes. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

private theorem eq_of_real_mapClusterPt_of_tendsto {T : Type*} {F : Filter T}
    {g : T → ℝ} {a b : ℝ} (ha : MapClusterPt a F g) (hb : Tendsto g F (𝓝 b)) : a = b := by
  let L := 𝓝 a ⊓ map g F
  let : NeBot L := ha
  have h₀ : Tendsto id L (𝓝 a) := tendsto_id.mono_left inf_le_left
  have h₁ : Tendsto id L (𝓝 b) := tendsto_id.mono_left (inf_le_right.trans hb)
  exact tendsto_nhds_unique h₀ h₁

set_option maxHeartbeats 4100000 in
/-- If the height converges along a flow, every
accumulation point has zero height slope. The argument
uses invariance under finite shifts of time and applies
in both time directions. -/
theorem gradient_orbit_cluster_height_slope_eq_zero
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model E) y)
    (Φ : M × ℝ → M) (hΦ : Continuous Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model E) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (F : Filter ℝ) (hShift : ∀ s : ℝ, Tendsto (fun t : ℝ => t + s) F F)
    {x y : M} {a : ℝ}
    (hHeight : Tendsto (fun t => f (Φ (x, t))) F (𝓝 a))
    (hPt : MapClusterPt y F (fun t => Φ (x, t))) :
    f y = a ∧ mfderiv (Model E) R f y (W y) = 0 := by
  have hAlong (s : ℝ) : f (Φ (y, s)) = a := by
    let G (z : M) := f (Φ (z, s))
    have hG : Continuous G := hf.continuous.comp (hΦ.comp (continuous_id.prodMk continuous_const))
    have hGCluster := hPt.continuousAt_comp hG.continuousAt
    have hGEnd : Tendsto (G ∘ fun t => Φ (x, t)) F (𝓝 a) := by
      have ht := hHeight.comp (hShift s)
      apply ht.congr
      intro t
      exact congrArg f (hAdd x t s)
    exact eq_of_real_mapClusterPt_of_tendsto hGCluster hGEnd
  refine ⟨(congrArg f (hZero y)).symm.trans (hAlong 0), ?_⟩
  have hD := (hasDerivAt_height_along_integralCurve f (hf.mdifferentiable (by simp)) W (hFlow y) 0).deriv
  rw [hZero y] at hD
  change deriv (fun s => f (Φ (y, s))) 0 = ((mfderiv (Model E) R f y (W y)) : ℝ) at hD
  rw [funext hAlong, deriv_const] at hD
  exact hD.symm

variable [T2Space M]

set_option maxHeartbeats 4100000 in
/-- An ascending gradient-like orbit either passes the
specified upper level or converges to its only possible
zero-slope accumulation point. -/
theorem gradient_orbit_ascends_past_or_converges
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model E) y)
    (Φ : M × ℝ → M) (hΦ : Continuous Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model E) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model E) R f y (W y))
    (x q : M) (u : ℝ) (hK : IsCompact (f ⁻¹' Icc (f x) u))
    (hUnique : ∀ y, f y ∈ Icc (f x) u → mfderiv (Model E) R f y (W y) = 0 → y = q) :
    (∃ t ≥ 0, u < f (Φ (x, t))) ∨ Tendsto (fun t => Φ (x, t)) atTop (𝓝 q) := by
  classical
  by_cases hEscape : ∃ t ≥ 0, u < f (Φ (x, t))
  · exact Or.inl hEscape
  right
  let g (t : ℝ) := f (Φ (x, t))
  have hMon : Monotone g := monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) W Φ hFlow hNonneg x
  have hBound (t : ℝ) (ht : 0 ≤ t) : g t ≤ u :=
    le_of_not_gt (fun h => hEscape ⟨t, ht, h⟩)
  have hLim : Tendsto g atTop (𝓝 (⨆ t, g t)) := by
    apply tendsto_atTop_ciSup hMon
    refine ⟨u, ?_⟩
    rintro _ ⟨t, rfl⟩
    by_cases ht : 0 ≤ t
    · exact hBound t ht
    · exact (hMon (le_of_not_ge ht)).trans (hBound 0 le_rfl)
  have hStay : ∀ᶠ t in atTop, Φ (x, t) ∈ f ⁻¹' Icc (f x) u := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ⟨(congrArg f (hZero x)).symm.trans_le (hMon ht), hBound t ht⟩
  refine hK.tendsto_nhds_of_unique_mapClusterPt hStay fun y hy hPt => ?_
  exact hUnique y hy
    (gradient_orbit_cluster_height_slope_eq_zero f hf W Φ hΦ hZero hFlow hAdd atTop
      (fun s => tendsto_atTop_add_const_right _ s tendsto_id) hLim hPt).2

set_option maxHeartbeats 4100000 in
/-- A backwards orbit either passes the specified lower
level or converges to its only possible zero-slope
accumulation point. -/
theorem gradient_orbit_descends_past_or_converges
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model E) y)
    (Φ : M × ℝ → M) (hΦ : Continuous Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model E) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model E) R f y (W y))
    (x p : M) (l : ℝ) (hK : IsCompact (f ⁻¹' Icc l (f x)))
    (hUnique : ∀ y, f y ∈ Icc l (f x) → mfderiv (Model E) R f y (W y) = 0 → y = p) :
    (∃ t ≤ 0, f (Φ (x, t)) < l) ∨ Tendsto (fun t => Φ (x, t)) atBot (𝓝 p) := by
  classical
  by_cases hEscape : ∃ t ≤ 0, f (Φ (x, t)) < l
  · exact Or.inl hEscape
  right
  let g (t : ℝ) := f (Φ (x, t))
  have hMon : Monotone g := monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) W Φ hFlow hNonneg x
  have hBound (t : ℝ) (ht : t ≤ 0) : l ≤ g t :=
    le_of_not_gt (fun h => hEscape ⟨t, ht, h⟩)
  have hLim : Tendsto g atBot (𝓝 (⨅ t, g t)) := by
    apply tendsto_atBot_ciInf hMon
    refine ⟨l, ?_⟩
    rintro _ ⟨t, rfl⟩
    by_cases ht : t ≤ 0
    · exact hBound t ht
    · exact (hBound 0 le_rfl).trans (hMon (le_of_not_ge ht))
  have hStay : ∀ᶠ t in atBot, Φ (x, t) ∈ f ⁻¹' Icc l (f x) := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact ⟨hBound t ht, (hMon ht).trans_eq (congrArg f (hZero x))⟩
  refine hK.tendsto_nhds_of_unique_mapClusterPt hStay fun y hy hPt => ?_
  exact hUnique y hy
    (gradient_orbit_cluster_height_slope_eq_zero f hf W Φ hΦ hZero hFlow hAdd atBot
      (fun s => tendsto_atBot_add_const_right _ s tendsto_id) hLim hPt).2

end

end Uniruledness.AbelianCover
