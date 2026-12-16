import Uniruledness.AbelianCover.SmoothFlowTargetLevelTime

/-! The regular part of a connecting orbit has a smooth
parametrization by height on the entire open interval
between its limiting critical values. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 4200000 in
/-- A connecting trajectory meets each height strictly
between its limiting values at a unique time. These times
and points vary smoothly throughout the open interval. -/
theorem exists_smooth_connecting_orbit_height_parametrization
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model E) y)
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model E).prod R) (Model E) ∞ Φ)
    (x p q : M) (hFlow : ∀ z, IsMIntegralCurve (I := Model E) (fun t => Φ (z, t)) W)
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model E) R f y (W y))
    (hPos : ∀ y, f y ∈ Ioo (f p) (f q) → (0 : ℝ) < mfderiv (Model E) R f y (W y))
    (hP : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p))
    (hQ : Tendsto (fun t => Φ (x, t)) atTop (𝓝 q)) :
    let A := Ioo (f p) (f q)
    ∃ (τ : ℝ → ℝ) (γ : ℝ → M),
      ContDiffOn ℝ ∞ τ A ∧ ContMDiffOn R (Model E) ∞ γ A ∧
      InjOn γ A ∧ (∀ r ∈ A, γ r = Φ (x, τ r) ∧ f (γ r) = r) ∧
      ∀ t, f (Φ (x, t)) ∈ A → τ (f (Φ (x, t))) = t ∧ γ (f (Φ (x, t))) = Φ (x, t) := by
  dsimp only
  let A := Ioo (f p) (f q)
  let g (t : ℝ) := f (Φ (x, t))
  have hγ₀ : ContMDiff R (Model E) ∞ (fun t : ℝ => Φ (x, t)) :=
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  have hG : ContMDiff R R ∞ g := hf.comp hγ₀
  have hDer (t : ℝ) : HasDerivAt g (mfderiv (Model E) R f (Φ (x, t)) (W (Φ (x, t)))) t :=
    hasDerivAt_height_along_integralCurve f (hf.mdifferentiable (by simp)) W (hFlow x) t
  have hMono : Monotone g :=
    monotone_of_deriv_nonneg (hG.contDiff.differentiable (by simp)) (fun t => by
      rw [(hDer t).deriv]
      exact hNonneg _)
  have hLower : Tendsto g atBot (𝓝 (f p)) := hf.continuous.continuousAt.tendsto.comp hP
  have hUpper : Tendsto g atTop (𝓝 (f q)) := hf.continuous.continuousAt.tendsto.comp hQ
  have hHit (r : ℝ) (hr : r ∈ A) : ∃! t, g t = r := by
    obtain ⟨s, hs⟩ := (hLower.eventually_lt_const hr.1).exists
    obtain ⟨t, ht⟩ := (hUpper.eventually_const_lt hr.2).exists
    have hst : s ≤ t := le_of_not_ge (fun h => (hs.trans ht).not_ge (hMono h))
    obtain ⟨w, hw, hgw⟩ := intermediate_value_Icc hst hG.continuous.continuousOn ⟨hs.le, ht.le⟩
    refine ⟨w, hgw, ?_⟩
    intro v hv
    exact eq_orbit_times_of_same_regular_height f hf W Φ hFlow hNonneg
      (fun y hy => hPos y (hy.symm ▸ hr)) x hv hgw
  let F (z : ℝ × ℝ) := g z.2 - z.1
  have hFS : ContMDiff (R.prod R) R ∞ F := (hG.comp contMDiff_snd).sub contMDiff_fst
  have hFHit (r : ℝ) (hr : r ∈ A) : ∃! t, F (r, t) = 0 := by
    obtain ⟨t, ht, hU⟩ := hHit r hr
    exact ⟨t, sub_eq_zero.mpr ht, fun s hs => hU s (sub_eq_zero.mp hs)⟩
  have hTrans (r : ℝ) (hr : r ∈ A) (t : ℝ) (ht : F (r, t) = 0) :
      ∃ d ≠ 0, HasDerivAt (fun s => F (r, s)) d t := by
    have he : g t = r := sub_eq_zero.mp ht
    have hIn : f (Φ (x, t)) ∈ Ioo (f p) (f q) := by
      change g t ∈ A
      rwa [he]
    exact ⟨_, (hPos _ hIn).ne', (hDer t).sub_const r⟩
  obtain ⟨τ, hτ, hτHit⟩ := exists_smooth_level_hitting_time_of_unique F hFS 0 isOpen_Ioo hFHit hTrans
  let γ (r : ℝ) := Φ (x, τ r)
  have hγ : ContMDiffOn R (Model E) ∞ γ A := hγ₀.comp_contMDiffOn hτ
  have hHeight (r : ℝ) (hr : r ∈ A) : f (γ r) = r := sub_eq_zero.mp (hτHit r hr)
  refine ⟨τ, γ, hτ.contDiffOn, hγ, ?_, fun r hr => ⟨rfl, hHeight r hr⟩, ?_⟩
  · intro a ha b hb he
    exact (hHeight a ha).symm.trans ((congrArg f he).trans (hHeight b hb))
  · intro t ht
    have he : τ (g t) = t := (hHit (g t) ht).unique (hHeight _ ht) rfl
    exact ⟨he, congrArg (fun s => Φ (x, s)) he⟩

end

end Uniruledness.AbelianCover
