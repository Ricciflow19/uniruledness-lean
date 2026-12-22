import Uniruledness.AbelianCover.RegularOrbitSegmentHeightParametrization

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
  apply exists_smooth_orbit_height_parametrization_of_brackets f hf W Φ hΦ x hFlow hNonneg
    (fun t ht => hPos (Φ (x, t)) ht)
  intro r hr
  have hLower : Tendsto (fun t => f (Φ (x, t))) atBot (𝓝 (f p)) :=
    hf.continuous.continuousAt.tendsto.comp hP
  have hUpper : Tendsto (fun t => f (Φ (x, t))) atTop (𝓝 (f q)) :=
    hf.continuous.continuousAt.tendsto.comp hQ
  obtain ⟨s, hs⟩ := (hLower.eventually_lt_const hr.1).exists
  obtain ⟨t, ht⟩ := (hUpper.eventually_const_lt hr.2).exists
  exact ⟨s, t, hs, ht⟩

end

end Uniruledness.AbelianCover
