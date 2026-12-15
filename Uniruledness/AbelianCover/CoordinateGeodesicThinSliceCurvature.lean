import Uniruledness.AbelianCover.CoordinateGeodesicThinSlice
import Uniruledness.AbelianCover.ThinTubeSliceCurvature

/-! Positive scalar curvature at small nonzero radii in an actual geodesic tube. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {M I J : Type*} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Slice (I J : Type*) := V (I ⊕ J)
private abbrev Param (I J : Type*) := ℝ × Slice I J

set_option maxHeartbeats 1000000 in
/-- The round thin-slice estimate only needs the limiting block identities
near the point under consideration. -/
theorem thinTubeRoundSliceScalarCurvature_exists_positive_lower_bound_at
    (A : ℝ → Slice I J → Matrix I I ℝ) (C : ℝ → Slice I J → Matrix I J ℝ)
    (B : ℝ → Slice I J → Matrix J J ℝ) (b : V J → Matrix J J ℝ)
    (z₀ : Slice I J) (hDim : 1 < Fintype.card I)
    (hA₀ : ∀ᶠ z in 𝓝 z₀, A 0 z = conformalCoordinateMetric roundStereographicScale (firstCoordinateProjection z))
    (hB₀ : ∀ᶠ z in 𝓝 z₀, B 0 z = b (secondCoordinateProjection z))
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun p : Param I J => A p.1 p.2 i j) (0, z₀))
    (hC : ∀ i j, ContDiffAt ℝ 2 (fun p : Param I J => C p.1 p.2 i j) (0, z₀))
    (hB : ∀ i j, ContDiffAt ℝ 2 (fun p : Param I J => B p.1 p.2 i j) (0, z₀))
    (hbDet : IsUnit (b (secondCoordinateProjection z₀)).det) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ r in 𝓝 0, r ≠ 0 →
      β / r ^ 2 < coordinateScalarCurvature (thinTubeSliceMetric A C B r)
        (coordinateChristoffel (thinTubeSliceMetric A C B r)) z₀ := by
  classical
  let A' (r : ℝ) (z : Slice I J) := if r = 0 then
    conformalCoordinateMetric roundStereographicScale (firstCoordinateProjection z) else A r z
  let B' (r : ℝ) (z : Slice I J) := if r = 0 then b (secondCoordinateProjection z) else B r z
  have hProj : Tendsto (Prod.snd : Param I J → Slice I J) (𝓝 (0, z₀)) (𝓝 z₀) :=
    continuous_snd.continuousAt
  have hA' : (fun p : Param I J => A' p.1 p.2) =ᶠ[𝓝 (0, z₀)] (fun p => A p.1 p.2) := by
    filter_upwards [hProj.eventually hA₀] with p hp
    by_cases hr : p.1 = 0
    · simpa only [A', hr, if_pos] using hp.symm
    · simp [A', hr]
  have hB' : (fun p : Param I J => B' p.1 p.2) =ᶠ[𝓝 (0, z₀)] (fun p => B p.1 p.2) := by
    filter_upwards [hProj.eventually hB₀] with p hp
    by_cases hr : p.1 = 0
    · simpa only [B', hr, if_pos] using hp.symm
    · simp [B', hr]
  obtain ⟨β, hβ, hPos⟩ := thinTubeRoundSliceScalarCurvature_exists_positive_lower_bound
    A' C B' b (K := {z₀}) isCompact_singleton hDim
    (by simp [A']) (by simp [B'])
    (fun q hq i j => (mem_singleton_iff.mp hq).symm ▸ (hA i j).congr_of_eventuallyEq
      (hA'.mono fun p hp => congrFun (congrFun hp i) j))
    (fun q hq i j => (mem_singleton_iff.mp hq).symm ▸ hC i j)
    (fun q hq i j => (mem_singleton_iff.mp hq).symm ▸ (hB i j).congr_of_eventuallyEq
      (hB'.mono fun p hp => congrFun (congrFun hp i) j))
    (fun q hq => (mem_singleton_iff.mp hq).symm ▸ hbDet)
  refine ⟨β, hβ, ?_⟩
  filter_upwards [hPos] with r hr hne
  have hMetric : thinTubeSliceMetric A' C B' r = thinTubeSliceMetric A C B r := by
    funext z
    simp [thinTubeSliceMetric, A', B', hne]
  simpa only [hMetric] using hr z₀ (mem_singleton z₀) hne

set_option maxHeartbeats 1700000 in
/-- An actual geodesic slice with a round angular limiting metric and
nonsingular base block has scalar curvature bounded below by `β/r²`
at nearby nonzero radii. -/
theorem coordinateGeodesicThinSlice_exists_positive_scalar_lower_bound
    (g : V M → Matrix M M ℝ) (Ψ : Param I J → V M × V M) (z₀ : Slice I J)
    (b : V J → Matrix J J ℝ) (hDim : 1 < Fintype.card I)
    (hΨ : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ Ψ p)
    (hg : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ∀ a b, ContDiffAt ℝ ∞ (fun x => g x a b) (Ψ p).1)
    (hSymm : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ∀ a b, g (Ψ p).1 a b = g (Ψ p).1 b a)
    (hAngular₀ : ∀ᶠ z in 𝓝 z₀, ∀ i, coordinateGeodesicAngularDifferential Ψ i (0, z) = 0)
    (hMixed₀ : ∀ᶠ z in 𝓝 z₀, ∀ i j,
      fderiv ℝ (coordinateGeodesicAngularDifferential Ψ i) (0, z) (1, 0) ⬝ᵥ
        (g (Ψ (0, z)).1 *ᵥ coordinateGeodesicTangentDifferential Ψ j (0, z)) = 0)
    (hRound : ∀ᶠ z in 𝓝 z₀, ∀ i j,
      fderiv ℝ (coordinateGeodesicAngularDifferential Ψ i) (0, z) (1, 0) ⬝ᵥ
        (g (Ψ (0, z)).1 *ᵥ fderiv ℝ (coordinateGeodesicAngularDifferential Ψ j) (0, z) (1, 0)) =
          conformalCoordinateMetric roundStereographicScale (firstCoordinateProjection z) i j)
    (hBase : ∀ᶠ z in 𝓝 z₀, ∀ i j, coordinateGeodesicTangentDifferential Ψ i (0, z) ⬝ᵥ
      (g (Ψ (0, z)).1 *ᵥ coordinateGeodesicTangentDifferential Ψ j (0, z)) = b (secondCoordinateProjection z) i j)
    (hbDet : IsUnit (b (secondCoordinateProjection z₀)).det) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ r in 𝓝 0, r ≠ 0 →
      β / r ^ 2 < coordinateScalarCurvature (coordinateGeodesicSlicePullbackMetric g Ψ r)
        (coordinateChristoffel (coordinateGeodesicSlicePullbackMetric g Ψ r)) z₀ := by
  obtain ⟨A, C, B, hA, hC, hB, hEq, _, hBT, hAT⟩ :=
    coordinateGeodesicSlicePullbackMetric_exists_thinTubeBlocks g Ψ z₀ hΨ hg hSymm hAngular₀ hMixed₀
  have hA₀ : ∀ᶠ z in 𝓝 z₀, A 0 z = conformalCoordinateMetric roundStereographicScale (firstCoordinateProjection z) := by
    filter_upwards [hAT, hRound] with z hz hRoundz
    ext i j
    exact (hz i j).trans (hRoundz i j)
  have hB₀ : ∀ᶠ z in 𝓝 z₀, B 0 z = b (secondCoordinateProjection z) := by
    filter_upwards [hBase] with z hz
    ext i j
    exact (hBT 0 z i j).trans (hz i j)
  obtain ⟨β, hβ, hPos⟩ := thinTubeRoundSliceScalarCurvature_exists_positive_lower_bound_at
    A C B b z₀ hDim hA₀ hB₀
    (fun i j => (hA i j).self_of_nhds.of_le (by simp)) (fun i j => ((hC i j).of_le (by simp)).contDiffAt)
    (fun i j => (hB i j).self_of_nhds.of_le (by simp)) hbDet
  rw [nhds_prod_eq] at hEq
  obtain ⟨R, hR, U, hU, hRU⟩ := eventually_prod_iff.mp hEq
  refine ⟨β, hβ, ?_⟩
  filter_upwards [hR, hPos] with r hr hp hne
  have hGerm : coordinateGeodesicSlicePullbackMetric g Ψ r =ᶠ[𝓝 z₀] thinTubeSliceMetric A C B r :=
    hU.mono fun _ hz => hRU hr hz
  rw [coordinateScalarCurvature_metric_congr hGerm]
  exact hp hne

end

end Uniruledness.AbelianCover
