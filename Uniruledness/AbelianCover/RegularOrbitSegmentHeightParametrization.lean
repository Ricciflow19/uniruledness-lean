import Uniruledness.AbelianCover.SmoothFlowTargetLevelTime

/-! A trajectory segment can be parametrized by height
where its own height slope is positive. -/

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
/-- A smooth nondecreasing trajectory has a smooth inverse
height coordinate between finite height brackets as long as
its height slope is positive there. Other trajectories can
have critical points at any of these heights. -/
theorem exists_smooth_orbit_height_parametrization_of_brackets
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model E) y)
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model E).prod R) (Model E) ∞ Φ)
    (x : M) (hFlow : ∀ z, IsMIntegralCurve (I := Model E) (fun t => Φ (z, t)) W)
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model E) R f y (W y))
    {a b : ℝ}
    (hPos : ∀ t : ℝ, f (Φ (x, t)) ∈ Ioo a b →
      (0 : ℝ) < mfderiv (Model E) R f (Φ (x, t)) (W (Φ (x, t))))
    (hBracket : ∀ r ∈ Ioo a b, ∃ s t, f (Φ (x, s)) < r ∧ r < f (Φ (x, t))) :
    let A := Ioo a b
    ∃ (τ : ℝ → ℝ) (γ : ℝ → M),
      ContDiffOn ℝ ∞ τ A ∧ ContMDiffOn R (Model E) ∞ γ A ∧
      InjOn γ A ∧ (∀ r ∈ A, γ r = Φ (x, τ r) ∧ f (γ r) = r) ∧
      ∀ t, f (Φ (x, t)) ∈ A → τ (f (Φ (x, t))) = t ∧ γ (f (Φ (x, t))) = Φ (x, t) := by
  dsimp only
  let A := Ioo a b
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
  have hHit (r : ℝ) (hr : r ∈ A) : ∃! t, g t = r := by
    obtain ⟨s, t, hs, ht⟩ := hBracket r hr
    have hst : s ≤ t := le_of_not_ge (fun h => (hs.trans ht).not_ge (hMono h))
    obtain ⟨w, hw, hgw⟩ := intermediate_value_Icc hst hG.continuous.continuousOn ⟨hs.le, ht.le⟩
    have hStrict (c d : ℝ) (hcd : c < d) (hc : g c = r) (hd : g d = r) : False := by
      have hSlope (z : ℝ) (hz : z ∈ interior (Icc c d)) : 0 < deriv g z := by
        have hz' := interior_subset hz
        have he : g z = r :=
          le_antisymm ((hMono hz'.2).trans_eq hd) (hc.symm.trans_le (hMono hz'.1))
        rw [(hDer z).deriv]
        apply hPos z
        change g z ∈ A
        rwa [he]
      have hInc := strictMonoOn_of_deriv_pos (convex_Icc c d) hG.continuous.continuousOn hSlope
      have hl := hInc (left_mem_Icc.mpr hcd.le) (right_mem_Icc.mpr hcd.le) hcd
      rw [hc, hd] at hl
      exact (lt_irrefl r) hl
    refine ⟨w, hgw, fun v hv => ?_⟩
    exact le_antisymm (le_of_not_gt (fun h => hStrict w v h hgw hv))
      (le_of_not_gt (fun h => hStrict v w h hv hgw))
  let F (z : ℝ × ℝ) := g z.2 - z.1
  have hFS : ContMDiff (R.prod R) R ∞ F := (hG.comp contMDiff_snd).sub contMDiff_fst
  have hFHit (r : ℝ) (hr : r ∈ A) : ∃! t, F (r, t) = 0 := by
    obtain ⟨t, ht, hU⟩ := hHit r hr
    exact ⟨t, sub_eq_zero.mpr ht, fun s hs => hU s (sub_eq_zero.mp hs)⟩
  have hTrans (r : ℝ) (hr : r ∈ A) (t : ℝ) (ht : F (r, t) = 0) :
      ∃ d ≠ 0, HasDerivAt (fun s => F (r, s)) d t := by
    have he : g t = r := sub_eq_zero.mp ht
    have hIn : f (Φ (x, t)) ∈ Ioo a b := by
      change g t ∈ A
      rwa [he]
    exact ⟨_, (hPos t hIn).ne', (hDer t).sub_const r⟩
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
