import Uniruledness.AbelianCover.TransportOfHeightChart
import Uniruledness.AbelianCover.GradientFlowAgreementOnHeightIntervals

/-! Height transport identifies local orbit segments on the
two sides of a transported chart. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D E M N : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace M] [ChartedSpace D M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N] [ChartedSpace E N]

/-- In a chart extended by height transport, a nearby
segment of a source orbit travels along a single target
orbit with the height-dependent hitting time. -/
theorem eventually_transported_height_chart_on_orbit
    {f : M → ℝ} {g : N → ℝ}
    (L : SmoothHeightTransport (D := D) f) (R : SmoothHeightTransport (D := E) g)
    (C T : OpenPartialHomeomorph M N) (b : ℝ)
    (hSrc : T.source = heightChartTransportDomain L R C b)
    (hT : (T : M → N) = heightChartTransport L R C b)
    (Φ : M × ℝ → M) (Ψ : N × ℝ → N) (τ : N × ℝ → ℝ)
    (hΦ : Continuous Φ) (hZero : ∀ x, Φ (x, 0) = x)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hBaseTime : ∀ z ∈ L.domain, ∃ t, L.go z = Φ (z.1, t))
    (hBaseEval : ∀ z ∈ L.domain, ∀ t, f (Φ (z.1, t)) = z.2 → L.go z = Φ (z.1, t))
    (hByTime : ∀ z, R.go z = Ψ (z.1, τ z))
    {x : M} (hx : x ∈ T.source) :
    let v := C (L.go (x, b))
    ∀ᶠ t in 𝓝 (0 : ℝ), (v, f (Φ (x, t))) ∈ R.domain ∧
      T (Φ (x, t)) = Ψ (v, τ (v, f (Φ (x, t)))) := by
  dsimp only
  have hDom : x ∈ heightChartTransportDomain L R C b := hSrc ▸ hx
  obtain ⟨s, hs⟩ := hBaseTime (x, b) hDom.1
  have hAt : ContinuousAt (fun t => Φ (x, t)) (0 : ℝ) :=
    (hΦ.comp (continuous_const.prodMk continuous_id)).continuousAt
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), Φ (x, t) ∈ T.source := by
    have hTendsto : Tendsto (fun t : ℝ => Φ (x, t)) (𝓝 0) (𝓝 (Φ (x, 0))) := hAt
    rw [hZero x] at hTendsto
    exact hTendsto.eventually (T.open_source.eventually_mem hx)
  filter_upwards [hNear] with t ht
  have htD : Φ (x, t) ∈ heightChartTransportDomain L R C b := hSrc ▸ ht
  have he : Φ (Φ (x, t), s - t) = L.go (x, b) := by
    rw [← hAdd, show t + (s - t) = s by ring, ← hs]
  have hBase : L.go (Φ (x, t), b) = L.go (x, b) :=
    (hBaseEval _ htD.1 (s - t) ((congrArg f he).trans (L.height_go (x, b) hDom.1))).trans he
  refine ⟨?_, ?_⟩
  · have hh := htD.2.2.2.2
    change (C (L.go (Φ (x, t), b)), f (Φ (x, t))) ∈ R.domain at hh
    rwa [hBase] at hh
  · rw [hT]
    change R.go (C (L.go (Φ (x, t), b)), f (Φ (x, t))) = _
    rw [hBase, hByTime]

variable [IsManifold 𝓘(ℝ, E) ∞ N]

set_option maxHeartbeats 4900000 in
/-- The time change between two transported orbit germs
has positive derivative when both height slopes are positive. -/
theorem exists_positive_time_change_for_transported_height_chart
    {f : M → ℝ} {g : N → ℝ} (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g)
    (L : SmoothHeightTransport (D := D) f) (R : SmoothHeightTransport (D := E) g)
    (C T : OpenPartialHomeomorph M N) (b : ℝ)
    (hSrc : T.source = heightChartTransportDomain L R C b)
    (hT : (T : M → N) = heightChartTransport L R C b)
    (Φ : M × ℝ → M) (Ψ : N × ℝ → N) (τ : N × ℝ → ℝ)
    (hΦ : Continuous Φ) (hZero : ∀ x, Φ (x, 0) = x)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hBaseTime : ∀ z ∈ L.domain, ∃ t, L.go z = Φ (z.1, t))
    (hBaseEval : ∀ z ∈ L.domain, ∀ t, f (Φ (z.1, t)) = z.2 → L.go z = Φ (z.1, t))
    (hByTime : ∀ z, R.go z = Ψ (z.1, τ z))
    (hτ : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ τ R.domain)
    (W : ∀ y : N, TangentSpace 𝓘(ℝ, E) y)
    (hFlow : ∀ y, IsMIntegralCurve (I := 𝓘(ℝ, E)) (fun t => Ψ (y, t)) W)
    (hSlope : R.slope = fun y => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g y (W y))
    {x : M} (hx : x ∈ T.source) {d : ℝ} (hd : 0 < d)
    (hDer : HasDerivAt (fun t => f (Φ (x, t))) d 0) :
    let v := C (L.go (x, b))
    let σ (t : ℝ) := τ (v, f (Φ (x, t)))
    ∃ s > 0, HasDerivAt σ s 0 ∧
      Ψ (v, σ 0) = T x ∧
      (fun t => T (Φ (x, t))) =ᶠ[𝓝 0] fun t => Ψ (v, σ t) := by
  dsimp only
  let v := C (L.go (x, b))
  let σ (t : ℝ) := τ (v, f (Φ (x, t)))
  have hDom : x ∈ heightChartTransportDomain L R C b := hSrc ▸ hx
  have hv : (v, f x) ∈ R.domain := hDom.2.2.2.2
  have hTransport := eventually_transported_height_chart_on_orbit L R C T b hSrc hT
    Φ Ψ τ hΦ hZero hAdd hBaseTime hBaseEval hByTime hx
  have hEq : (fun t => T (Φ (x, t))) =ᶠ[𝓝 (0 : ℝ)] fun t => Ψ (v, σ t) :=
    hTransport.mono (fun _ ht => ht.2)
  have h₀ : Ψ (v, σ 0) = T x := by
    have h := hEq.eq_of_nhds
    change T (Φ (x, 0)) = Ψ (v, σ 0) at h
    rw [hZero] at h
    exact h.symm
  have hτv : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => τ (v, t)) (f x) :=
    (hτ.contMDiffAt (R.open_domain.mem_nhds hv)).comp (f x)
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hτD := (hτv.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hσ : HasDerivAt σ (deriv (fun t => τ (v, t)) (f x) * d) 0 := by
    have he : f (Φ (x, 0)) = f x := congrArg f (hZero x)
    have hτD' : HasDerivAt (fun t => τ (v, t)) (deriv (fun t => τ (v, t)) (f x)) (f (Φ (x, 0))) :=
      he.symm ▸ hτD
    exact hτD'.comp 0 hDer
  have hgEq : (fun t => g (Ψ (v, σ t))) =ᶠ[𝓝 (0 : ℝ)] fun t => f (Φ (x, t)) := by
    filter_upwards [hTransport] with t ht
    have he : g (R.go (v, f (Φ (x, t)))) = f (Φ (x, t)) := R.height_go _ ht.1
    rwa [hByTime] at he
  let targetSlope : ℝ :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (Ψ (v, σ 0)) (W (Ψ (v, σ 0)))
  let timeSlope : ℝ := deriv (fun t => τ (v, t)) (f x) * d
  have hTarget : HasDerivAt (fun t => g (Ψ (v, t))) targetSlope (σ 0) :=
    hasDerivAt_height_along_integralCurve g (hg.mdifferentiable (by simp)) W (hFlow v) (σ 0)
  have hComp : HasDerivAt (fun t => g (Ψ (v, σ t))) (targetSlope * timeSlope) 0 :=
    hTarget.comp 0 hσ
  have hEval := hComp.deriv
  have hPos : 0 < targetSlope := by
    have he : Ψ (v, σ 0) = R.go (v, f x) := by rw [hByTime]; simp [σ, hZero]
    have hp : 0 < R.slope (Ψ (v, σ 0)) := he ▸ R.slope_go _ hv
    rwa [hSlope] at hp
  rw [hgEq.deriv_eq, hDer.deriv] at hEval
  exact ⟨timeSlope, (mul_pos_iff_of_pos_left hPos).mp (hEval ▸ hd), hσ, h₀, hEq⟩

end

end Uniruledness.AbelianCover
