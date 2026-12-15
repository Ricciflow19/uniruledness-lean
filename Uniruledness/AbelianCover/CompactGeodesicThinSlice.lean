import Uniruledness.AbelianCover.CoordinateGeodesicThinSliceCurvature
import Uniruledness.AbelianCover.CompactSmoothRadialDivision
import Uniruledness.AbelianCover.ThinTubeBlockLimitExtension

/-! Common smooth normalized blocks over a compact geodesic slice chart. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {M I J : Type*} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Slice (I J : Type*) := V (I ⊕ J)
private abbrev Param (I J : Type*) := ℝ × Slice I J

set_option maxHeartbeats 2300000 in
/-- The actual geodesic slices have one collection of smooth normalized
blocks on a neighborhood of a compact slice region. The globally
extended blocks have the exact limiting angular and base metrics. -/
theorem coordinateGeodesicSlicePullbackMetric_exists_compact_thinTubeBlocks
    (g : V M → Matrix M M ℝ) (Ψ : Param I J → V M × V M)
    (a : V I → Matrix I I ℝ) (b : V J → Matrix J J ℝ) {K : Set (Slice I J)}
    (haSymm : ∀ x i j, a x i j = a x j i) (hbSymm : ∀ x i j, b x i j = b x j i)
    (hΨ : ∀ q ∈ K, ∀ᶠ p in 𝓝 ((0 : ℝ), q), ContDiffAt ℝ ∞ Ψ p)
    (hg : ∀ q ∈ K, ∀ᶠ p in 𝓝 ((0 : ℝ), q), ∀ i j, ContDiffAt ℝ ∞ (fun x => g x i j) (Ψ p).1)
    (hSymm : ∀ q ∈ K, ∀ᶠ p in 𝓝 ((0 : ℝ), q), ∀ i j, g (Ψ p).1 i j = g (Ψ p).1 j i)
    (hAngular₀ : ∀ q ∈ K, ∀ᶠ z in 𝓝 q, ∀ i, coordinateGeodesicAngularDifferential Ψ i (0, z) = 0)
    (hMixed₀ : ∀ q ∈ K, ∀ᶠ z in 𝓝 q, ∀ i j,
      fderiv ℝ (coordinateGeodesicAngularDifferential Ψ i) (0, z) (1, 0) ⬝ᵥ
        (g (Ψ (0, z)).1 *ᵥ coordinateGeodesicTangentDifferential Ψ j (0, z)) = 0)
    (hRound : ∀ q ∈ K, ∀ᶠ z in 𝓝 q, ∀ i j,
      fderiv ℝ (coordinateGeodesicAngularDifferential Ψ i) (0, z) (1, 0) ⬝ᵥ
        (g (Ψ (0, z)).1 *ᵥ fderiv ℝ (coordinateGeodesicAngularDifferential Ψ j) (0, z) (1, 0)) =
        a (firstCoordinateProjection z) i j)
    (hBase : ∀ q ∈ K, ∀ᶠ z in 𝓝 q, ∀ i j, coordinateGeodesicTangentDifferential Ψ i (0, z) ⬝ᵥ
      (g (Ψ (0, z)).1 *ᵥ coordinateGeodesicTangentDifferential Ψ j (0, z)) = b (secondCoordinateProjection z) i j) :
    ∃ (A : ℝ → Slice I J → Matrix I I ℝ) (C : ℝ → Slice I J → Matrix I J ℝ)
      (B : ℝ → Slice I J → Matrix J J ℝ),
      (∀ z, A 0 z = a (firstCoordinateProjection z)) ∧
      (∀ z, B 0 z = b (secondCoordinateProjection z)) ∧
      (∀ r z i j, A r z i j = A r z j i) ∧ (∀ r z i j, B r z i j = B r z j i) ∧
      ∀ q ∈ K,
        ((fun p : Param I J => coordinateGeodesicSlicePullbackMetric g Ψ p.1 p.2) =ᶠ[𝓝 (0, q)]
          fun p => thinTubeSliceMetric A C B p.1 p.2) ∧
        ∀ᶠ p in 𝓝 ((0 : ℝ), q),
          (∀ i j, ContDiffAt ℝ ∞ (fun p : Param I J => A p.1 p.2 i j) p) ∧
          (∀ i j, ContDiffAt ℝ ∞ (fun p : Param I J => C p.1 p.2 i j) p) ∧
          ∀ i j, ContDiffAt ℝ ∞ (fun p : Param I J => B p.1 p.2 i j) p := by
  let G (p : Param I J) := coordinateGeodesicSlicePullbackMetric g Ψ p.1 p.2
  let u (i j : I) (p : Param I J) := G p (.inl i) (.inl j)
  let w (i : I) (j : J) (p : Param I J) := G p (.inl i) (.inr j)
  let A' (r : ℝ) (z : Slice I J) : Matrix I I ℝ := Matrix.of fun i j => radialDivision (radialDivision (u i j)) (r, z)
  let C (r : ℝ) (z : Slice I J) : Matrix I J ℝ := Matrix.of fun i j => radialDivision (radialDivision (w i j)) (r, z)
  let B' (r : ℝ) (z : Slice I J) : Matrix J J ℝ := Matrix.of fun i j => G (r, z) (.inr i) (.inr j)
  let A := thinTubeLimitBlockExtension A' (a ∘ firstCoordinateProjection)
  let B := thinTubeLimitBlockExtension B' (b ∘ secondCoordinateProjection)
  refine ⟨A, C, B, fun z => ?_, fun z => ?_, thinTubeLimitBlockExtension_symm _ _,
    thinTubeLimitBlockExtension_symm _ _, ?_⟩
  · exact (thinTubeLimitBlockExtension_zero _ _ z).trans (coordinateSymmetricPart_eq _ (haSymm _))
  · exact (thinTubeLimitBlockExtension_zero _ _ z).trans (coordinateSymmetricPart_eq _ (hbSymm _))
  intro q hq
  obtain ⟨Aq, Cq, Bq, hAq, hCq, hBq, hEq, hSq, hBT, hAT⟩ :=
    coordinateGeodesicSlicePullbackMetric_exists_thinTubeBlocks g Ψ q (hΨ q hq) (hg q hq) (hSymm q hq)
      (hAngular₀ q hq) (hMixed₀ q hq)
  have hA' : (fun p : Param I J => A' p.1 p.2) =ᶠ[𝓝 ((0 : ℝ), q)] fun p => Aq p.1 p.2 := by
    have hCoe (i j : I) := radialDivision_twice_eventuallyEq_of_smooth_factor (u i j)
      (fun p : Param I J => Aq p.1 p.2 i j) q (hAq i j)
      (hEq.mono fun p hp => congrFun (congrFun hp (.inl i)) (.inl j))
    filter_upwards [Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hCoe i)] with p hp
    ext i j
    exact hp i j
  have hC : (fun p : Param I J => C p.1 p.2) =ᶠ[𝓝 ((0 : ℝ), q)] fun p => Cq p.1 p.2 := by
    have hCoe (i : I) (j : J) := radialDivision_twice_eventuallyEq_of_smooth_factor (w i j)
      (fun p : Param I J => Cq p.1 p.2 i j) q (.of_forall fun _ => (hCq i j).contDiffAt)
      (hEq.mono fun p hp => congrFun (congrFun hp (.inl i)) (.inr j))
    filter_upwards [Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hCoe i)] with p hp
    ext i j
    exact hp i j
  have hB' : (fun p : Param I J => B' p.1 p.2) =ᶠ[𝓝 ((0 : ℝ), q)] fun p => Bq p.1 p.2 := by
    filter_upwards [hEq] with p hp
    ext i j
    exact congrFun (congrFun hp (.inr i)) (.inr j)
  have hS₀ : Tendsto (fun z : Slice I J => ((0 : ℝ), z)) (𝓝 q) (𝓝 (0, q)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hA₀ : ∀ᶠ z in 𝓝 q, A' 0 z = a (firstCoordinateProjection z) := by
    filter_upwards [hS₀.eventually hA', hAT, hRound q hq] with z hz hAz hr
    rw [hz]
    ext i j
    exact (hAz i j).trans (hr i j)
  have hB₀ : ∀ᶠ z in 𝓝 q, B' 0 z = b (secondCoordinateProjection z) := by
    filter_upwards [hS₀.eventually hB', hBase q hq] with z hz hb
    rw [hz]
    ext i j
    exact (hBT 0 z i j).trans (hb i j)
  have hA'S : ∀ᶠ p in 𝓝 ((0 : ℝ), q), ∀ i j, A' p.1 p.2 i j = A' p.1 p.2 j i := by
    filter_upwards [hA', hSq] with p hp hs i j
    rw [hp]
    exact hs.1 i j
  have hB'S : ∀ᶠ p in 𝓝 ((0 : ℝ), q), ∀ i j, B' p.1 p.2 i j = B' p.1 p.2 j i := by
    filter_upwards [hB', hSq] with p hp hs i j
    rw [hp]
    exact hs.2 i j
  have hA := (thinTubeLimitBlockExtension_eventuallyEq A' (a ∘ firstCoordinateProjection) q hA₀ hA'S).trans hA'
  have hB := (thinTubeLimitBlockExtension_eventuallyEq B' (b ∘ secondCoordinateProjection) q hB₀ hB'S).trans hB'
  refine ⟨?_, ?_⟩
  · filter_upwards [hEq, hA, hB, hC] with p hp ha hb hc
    change A p.1 p.2 = Aq p.1 p.2 at ha
    change B p.1 p.2 = Bq p.1 p.2 at hb
    simpa only [thinTubeSliceMetric, ha, hb, hc] using hp
  · filter_upwards [hA.eventuallyEq_nhds, hB.eventuallyEq_nhds, hC.eventuallyEq_nhds,
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hAq i),
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hBq i)] with p ha hb hc haq hbq
    exact ⟨fun i j => (haq i j).congr_of_eventuallyEq (ha.mono fun z hz => congrFun (congrFun hz i) j),
      fun i j => (hCq i j).contDiffAt.congr_of_eventuallyEq (hc.mono fun z hz => congrFun (congrFun hz i) j),
      fun i j => (hbq i j).congr_of_eventuallyEq (hb.mono fun z hz => congrFun (congrFun hz i) j)⟩

end

end Uniruledness.AbelianCover
