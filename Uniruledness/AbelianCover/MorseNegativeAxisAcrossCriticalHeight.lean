import Uniruledness.AbelianCover.TransportedNegativeMorseDisk
import Uniruledness.AbelianCover.CompactGradientOrbitLimits

/-! Negative directions that avoid a lower critical point
can be transported across its height along the gradient flow. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 3800000 in
/-- A backward trajectory hits a prescribed level
transversely if it cannot stop at the only intervening
zero of the height slope before reaching that level. -/
theorem exists_transverse_backward_height_hit_away_from_critical_point
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (Φ : M × ℝ → M) (hΦ : Continuous Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    {x p : M} {k : ℝ} (hk : k ≤ f x)
    (hCompact : IsCompact (f ⁻¹' Icc k (f x)))
    (hFixed : ∀ t, Φ (p, t) = p)
    (hPos : ∀ y, f y ∈ Icc k (f x) → y ≠ p → (0 : ℝ) < mfderiv (Model D) R f y (W y))
    (hAvoid : f p < k ∨ ¬ Tendsto (fun t => Φ (x, t)) atBot (𝓝 p)) :
    (x, k) ∈ transverseFlowHeightDomain f W Φ := by
  have hUnique (y : M) (hy : f y ∈ Icc k (f x)) (hz : mfderiv (Model D) R f y (W y) = 0) : y = p :=
    by_contra fun h => (hPos y hy h).ne' hz
  have hEsc : ∃ t ≤ 0, f (Φ (x, t)) < k := by
    rcases gradient_orbit_descends_past_or_converges f hf W Φ hΦ hZero hFlow hAdd hNonneg
      x p k hCompact hUnique with he | hLim
    · exact he
    · rcases hAvoid with hp | hn
      · have hStay : ∀ᶠ t in atBot, f (Φ (x, t)) < k :=
          (hf.continuous.continuousAt.tendsto.comp hLim).eventually (Iio_mem_nhds hp)
        exact (eventually_le_atBot (0 : ℝ) |>.and hStay).exists
      · exact (hn hLim).elim
  obtain ⟨t, ht, hBelow⟩ := hEsc
  have hHeightCont : Continuous (fun s => f (Φ (x, s))) :=
    hf.continuous.comp (hΦ.comp (continuous_const.prodMk continuous_id))
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht hHeightCont.continuousOn
    (show k ∈ Icc (f (Φ (x, t))) (f (Φ (x, 0))) from ⟨hBelow.le, (hZero x).symm ▸ hk⟩)
  change f (Φ (x, s)) = k at hs
  have hNear : f (Φ (x, s)) ∈ Icc k (f x) := by
    rw [hs]
    exact ⟨le_rfl, hk⟩
  have hNe : Φ (x, s) ≠ p := by
    intro he
    rcases hAvoid with hp | hn
    · exact hp.ne ((congrArg f he).symm.trans hs)
    · apply hn
      apply (tendsto_atBot_orbit_time_shift_iff Φ hZero hAdd x p s).mp
      simpa only [he, hFixed] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => p) atBot (𝓝 p))
  exact ⟨s, hs, hPos _ hNear hNe⟩

end

end Uniruledness.AbelianCover
