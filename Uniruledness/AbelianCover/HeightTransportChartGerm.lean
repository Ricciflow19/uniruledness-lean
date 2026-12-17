import Uniruledness.AbelianCover.TransportOfHeightChart

/-! Height transport preserves a chart germ on a reference
level whenever the two local flows agree in that chart. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D E M N : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace M] [ChartedSpace D M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N] [ChartedSpace E N]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ

set_option maxHeartbeats 4600000 in
/-- Extension by height transport agrees with the starting
chart near a transverse reference level point if it matches
the two flows there. -/
theorem eventually_height_chart_transport_eq_of_local_flow_match
    {f : M → ℝ} {g : N → ℝ}
    (L : SmoothHeightTransport (D := D) f) (R : SmoothHeightTransport (D := E) g)
    (C : OpenPartialHomeomorph M N) (b : ℝ) {x₀ : M} (hx₀ : x₀ ∈ C.source)
    (hHeight : ∀ x ∈ C.source, g (C x) = f x)
    (Φ : M × ℝ → M) (Ψ : N × ℝ → N) (τ : M × ℝ → ℝ)
    (hτ : ContinuousOn τ L.domain) (hByTime : ∀ z, L.go z = Φ (z.1, τ z))
    (hDom : (x₀, b) ∈ L.domain) (hτ₀ : τ (x₀, b) = 0)
    (hL₀ : 0 < L.slope x₀) (hR₀ : 0 < R.slope (C x₀))
    (hΦ₀ : ∀ x, Φ (x, 0) = x)
    (hΨ₀ : ∀ y, Ψ (y, 0) = y)
    (hΨAdd : ∀ y s t, Ψ (y, s + t) = Ψ (Ψ (y, s), t))
    (hReach : ∀ y t, 0 < R.slope (Ψ (y, t)) → (y, g (Ψ (y, t))) ∈ R.domain)
    (hEval : ∀ z ∈ R.domain, ∀ t, g (Ψ (z.1, t)) = z.2 → R.go z = Ψ (z.1, t))
    (hMatch : ∀ᶠ z : M × ℝ in 𝓝 (x₀, 0), z.1 ∈ C.source ∧ Φ z ∈ C.source ∧
      Ψ (C z.1, z.2) = C (Φ z)) :
    ∀ᶠ x in 𝓝 x₀, x ∈ heightChartTransportDomain L R C b ∧ heightChartTransport L R C b x = C x := by
  let A := (fun x : M => (x, b)) ⁻¹' L.domain
  let u (x : M) := L.go (x, b)
  have hA : IsOpen A := (continuous_id.prodMk continuous_const).isOpen_preimage _ L.open_domain
  have hAt : x₀ ∈ A := hDom
  have hPair : ContinuousAt (fun x : M => (x, b)) x₀ :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hτAt : ContinuousAt (fun x => τ (x, b)) x₀ :=
    (hτ.continuousAt (L.open_domain.mem_nhds hDom)).comp' (f := fun x : M => (x, b)) hPair
  have hSmallTime : Tendsto (fun x => (x, τ (x, b))) (𝓝 x₀) (𝓝 (x₀, 0)) := by
    have ht := continuousAt_id.prodMk hτAt
    change Tendsto (fun x => (x, τ (x, b))) (𝓝 x₀) (𝓝 (x₀, τ (x₀, b))) at ht
    rwa [hτ₀] at ht
  have hu₀ : u x₀ = x₀ := by rw [show u x₀ = Φ (x₀, τ (x₀, b)) from hByTime _, hτ₀, hΦ₀]
  have hU : ContinuousAt u x₀ := (L.smooth_go.continuousOn.continuousAt
    (L.open_domain.mem_nhds hDom)).comp' (f := fun x : M => (x, b)) hPair
  have hPosL : ∀ᶠ x in 𝓝 x₀, 0 < L.slope x := L.continuous_slope.continuousAt.eventually (Ioi_mem_nhds hL₀)
  have hPosC : ∀ᶠ x in 𝓝 x₀, 0 < R.slope (C x) := by
    have h := R.continuous_slope.continuousAt.comp
      (C.continuousOn.continuousAt (C.open_source.mem_nhds hx₀))
    exact h.eventually (Ioi_mem_nhds hR₀)
  have hPosU : ∀ᶠ x in 𝓝 x₀, 0 < R.slope (C (u x)) := by
    have h' : Tendsto u (𝓝 x₀) (𝓝 x₀) := by
      have he : Tendsto u (𝓝 x₀) (𝓝 (u x₀)) := hU
      rwa [hu₀] at he
    exact h'.eventually hPosC
  filter_upwards [hA.eventually_mem hAt, hSmallTime.eventually hMatch, hPosL, hPosC, hPosU]
    with x hx hMatchx hxPos hPosCx hPosUx
  obtain ⟨hxC, huC, hMatchEq⟩ := hMatchx
  have hUTime : u x = Φ (x, τ (x, b)) := hByTime (x, b)
  change Ψ (C x, τ (x, b)) = C (Φ (x, τ (x, b))) at hMatchEq
  rw [← hUTime] at hMatchEq
  have huC' : u x ∈ C.source := by
    change Φ (x, τ (x, b)) ∈ C.source at huC
    rwa [hUTime]
  have hBack : Ψ (C (u x), -τ (x, b)) = C x := by
    rw [← hMatchEq, ← hΨAdd, add_neg_cancel, hΨ₀]
  have hHit : (C (u x), f x) ∈ R.domain := by
    have he := hReach (C (u x)) (-τ (x, b)) (hBack.symm ▸ hPosCx)
    rwa [hBack, hHeight x hxC] at he
  refine ⟨⟨hx, hxPos, huC', hPosUx, hHit⟩, ?_⟩
  change R.go (C (u x), f x) = C x
  exact (hEval _ hHit _ ((congrArg g hBack).trans (hHeight x hxC))).trans hBack

end

end Uniruledness.AbelianCover
