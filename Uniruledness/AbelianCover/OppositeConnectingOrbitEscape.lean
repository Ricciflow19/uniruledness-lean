import Uniruledness.AbelianCover.CompactGradientOrbitLimits
import Uniruledness.AbelianCover.ConnectingOrbitHeightParametrization

/-! With a unique connection at a regular reference
level, an opposite branch cannot accumulate at both
endpoints and must leave the intervening height interval
at its other end. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 4400000 in
/-- A point on the same regular level as a point of the
unique connecting orbit belongs to another orbit whenever
it is distinct from that connecting point. -/
theorem not_both_morse_limits_of_distinct_same_height_orbit
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model E) y)
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model E).prod R) (Model E) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model E) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model E) R f y (W y))
    {x p q : M} (hx : f x ∈ Ioo (f p) (f q))
    (hPos : ∀ y, f y ∈ Ioo (f p) (f q) → (0 : ℝ) < mfderiv (Model E) R f y (W y))
    (hUnique : ∀ z : M, f z = f x →
      Tendsto (fun t => Φ (z, t)) atBot (𝓝 p) →
      Tendsto (fun t => Φ (z, t)) atTop (𝓝 q) → z = x)
    {y : M} {s : ℝ} (hy : f y ∈ Ioo (f p) (f q))
    (hHeight : f (Φ (x, s)) = f y) (hDistinct : Φ (x, s) ≠ y) :
    ¬(Tendsto (fun t => Φ (y, t)) atBot (𝓝 p) ∧ Tendsto (fun t => Φ (y, t)) atTop (𝓝 q)) := by
  rintro ⟨hP, hQ⟩
  obtain ⟨τ, γ, _, _, _, hHit, _⟩ :=
    exists_smooth_connecting_orbit_height_parametrization f hf W Φ hΦ y p q hFlow hNonneg hPos hP hQ
  obtain ⟨hγ, hVal⟩ := hHit (f x) hx
  let t := τ (f x)
  have htVal : f (Φ (y, t)) = f x := hγ ▸ hVal
  have hx' : Φ (y, t) = x := hUnique _ htVal
    ((tendsto_atBot_orbit_time_shift_iff Φ hZero hAdd y p t).mpr hP)
    ((tendsto_atTop_orbit_time_shift_iff Φ hZero hAdd y q t).mpr hQ)
  have hOrbit : Φ (y, t + s) = Φ (x, s) := by rw [hAdd, hx']
  have hTime : t + s = 0 := eq_orbit_times_of_same_regular_height f hf W Φ hFlow hNonneg
    (fun z hz => hPos z (hz.symm ▸ hy)) y ((congrArg f hOrbit).trans hHeight) (congrArg f (hZero y))
  exact hDistinct (hOrbit.symm.trans (hTime ▸ hZero y))

set_option maxHeartbeats 4500000 in
/-- Opposite branches to a unique connection escape the
interval of critical values. A branch tending back to the
lower endpoint exits above the upper endpoint, and a
branch tending forward to the upper endpoint exits below
the lower endpoint. -/
theorem opposite_connecting_orbit_escapes
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model E) y)
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model E).prod R) (Model E) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model E) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model E) R f y (W y))
    {x p q : M} (hCompact : IsCompact (f ⁻¹' Icc (f p) (f q))) (hx : f x ∈ Ioo (f p) (f q))
    (hPos : ∀ y, f y ∈ Ioo (f p) (f q) → (0 : ℝ) < mfderiv (Model E) R f y (W y))
    (hUnique : ∀ z : M, f z = f x →
      Tendsto (fun t => Φ (z, t)) atBot (𝓝 p) →
      Tendsto (fun t => Φ (z, t)) atTop (𝓝 q) → z = x)
    (hUpper : ∀ z, f z ∈ Ioc (f p) (f q) → mfderiv (Model E) R f z (W z) = 0 → z = q)
    (hLower : ∀ z, f z ∈ Ico (f p) (f q) → mfderiv (Model E) R f z (W z) = 0 → z = p)
    {y : M} {s : ℝ} (hy : f y ∈ Ioo (f p) (f q))
    (hHeight : f (Φ (x, s)) = f y) (hDistinct : Φ (x, s) ≠ y) :
    (Tendsto (fun t => Φ (y, t)) atBot (𝓝 p) → ∃ t ≥ 0, f q < f (Φ (y, t))) ∧
    (Tendsto (fun t => Φ (y, t)) atTop (𝓝 q) → ∃ t ≤ 0, f (Φ (y, t)) < f p) := by
  have hNot := not_both_morse_limits_of_distinct_same_height_orbit f hf W Φ hΦ hZero hFlow
    hAdd hNonneg hx hPos hUnique hy hHeight hDistinct
  constructor
  · intro hP
    have hZeroSlope (z : M) (hz : f z ∈ Icc (f y) (f q)) : mfderiv (Model E) R f z (W z) = 0 → z = q :=
      hUpper z ⟨hy.1.trans_le hz.1, hz.2⟩
    rcases gradient_orbit_ascends_past_or_converges f hf W Φ hΦ.continuous hZero hFlow hAdd
      hNonneg y q (f q) (hCompact.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
        (preimage_mono (Icc_subset_Icc hy.1.le le_rfl))) hZeroSlope with h | hQ
    · exact h
    · exact (hNot ⟨hP, hQ⟩).elim
  · intro hQ
    have hZeroSlope (z : M) (hz : f z ∈ Icc (f p) (f y)) : mfderiv (Model E) R f z (W z) = 0 → z = p :=
      hLower z ⟨hz.1, hz.2.trans_lt hy.2⟩
    rcases gradient_orbit_descends_past_or_converges f hf W Φ hΦ.continuous hZero hFlow hAdd
      hNonneg y p (f p) (hCompact.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
        (preimage_mono (Icc_subset_Icc le_rfl hy.2.le))) hZeroSlope with h | hP
    · exact h
    · exact (hNot ⟨hP, hQ⟩).elim

end

end Uniruledness.AbelianCover
