import Uniruledness.AbelianCover.SmoothTransverseFlowHeight

/-! The smooth transport between heights on transverse
segments of one gradient-like flow. -/

namespace Uniruledness.AbelianCover

open Bundle Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ

/-- Transport to a prescribed height at a transverse hit.
From a transverse starting point, the reverse transport
recovers that point. -/
structure SmoothHeightTransport (f : M → ℝ) where
  slope : M → ℝ
  continuous_slope : Continuous slope
  domain : Set (M × ℝ)
  open_domain : IsOpen domain
  go : M × ℝ → M
  smooth_go : ContMDiffOn ((Model D).prod R) (Model D) ∞ go domain
  height_go : ∀ z ∈ domain, f (go z) = z.2
  slope_go : ∀ z ∈ domain, 0 < slope (go z)
  reverse : ∀ z ∈ domain, 0 < slope z.1 →
    (go z, f z.1) ∈ domain ∧ go (go z, f z.1) = z.1

variable [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

/-- The transverse height transport of a nondecreasing
gradient-like flow, together with its evaluation on any
transverse hit. -/
theorem exists_smoothHeightTransport_of_flow
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞
      (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y)) :
    ∃ (B : SmoothHeightTransport (D := D) f) (τ : M × ℝ → ℝ),
      ContMDiffOn ((Model D).prod R) R ∞ τ B.domain ∧
      (∀ z, B.go z = Φ (z.1, τ z)) ∧
      B.domain = transverseFlowHeightDomain f W Φ ∧
      (B.slope = fun y => mfderiv (Model D) R f y (W y)) ∧
      ∀ z ∈ B.domain, ∀ t, f (Φ (z.1, t)) = z.2 → B.go z = Φ (z.1, t) := by
  obtain ⟨hA, τ, hτ, hHit, hReturn⟩ :=
    exists_smooth_transverse_flow_height_time f hf W hW Φ hΦ hZero hFlow hAdd hNonneg
  let B : SmoothHeightTransport (D := D) f :=
    { slope := fun y => mfderiv (Model D) R f y (W y)
      continuous_slope := continuous_morse_height_slope f hf W hW
      domain := transverseFlowHeightDomain f W Φ
      open_domain := hA
      go := fun z => Φ (z.1, τ z)
      smooth_go := hΦ.comp_contMDiffOn (contMDiff_fst.contMDiffOn.prodMk hτ)
      height_go := fun z hz => (hHit z hz).1
      slope_go := fun z hz => (hHit z hz).2.1
      reverse := hReturn }
  refine ⟨B, τ, hτ, fun _ => rfl, rfl, rfl, ?_⟩
  intro z hz t ht
  change Φ (z.1, τ z) = Φ (z.1, t)
  rw [← (hHit z hz).2.2 t ht]

end

end Uniruledness.AbelianCover
