import Uniruledness.AbelianCover.CompactGeodesicThinSlice
import Uniruledness.AbelianCover.CoordinateGeodesicBentMetric

/-! Uniform ambient scalar curvature bounds on compact geodesic tube charts. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {M I J : Type*} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Slice (I J : Type*) := V (I ⊕ J)
private abbrev Param (I J : Type*) := ℝ × Slice I J
private abbrev Collar (J : Type*) := V (PUnit.{1} ⊕ J)

set_option maxHeartbeats 2600000 in
/-- The strict ambient PSC bound persists uniformly on the thin
actual tube over a compact slice region. Its slice matrices are
positive definite at all sufficiently small nonzero radii. -/
theorem coordinateGeodesicCollar_compact_exists_positive_uniform_lower_bound
    (g : V M → Matrix M M ℝ) (Ψ : Param I J → V M × V M)
    (A : ℝ → Slice I J → Matrix I I ℝ) (C : ℝ → Slice I J → Matrix I J ℝ)
    (B : ℝ → Slice I J → Matrix J J ℝ) {K : Set (Slice I J)} (hK : IsCompact K)
    (hDim : Fintype.card (PUnit.{1} ⊕ (I ⊕ J)) = Fintype.card M)
    (hΨ : ∀ q ∈ K, ∀ᶠ p in 𝓝 ((0 : ℝ), q), ContDiffAt ℝ ∞ Ψ p)
    (hg : ∀ q ∈ K, ∀ᶠ y in 𝓝 (Ψ (0, q)).1, ∀ i j, ContDiffAt ℝ ∞ (fun w => g w i j) y)
    (hPD : ∀ q ∈ K, ∀ᶠ y in 𝓝 (Ψ (0, q)).1, (g y).PosDef)
    (hSc : ∀ q ∈ K, 0 < coordinateScalarCurvature g (coordinateChristoffel g) (Ψ (0, q)).1)
    (hEq : ∀ q ∈ K, (fun p : Param I J => coordinateGeodesicSlicePullbackMetric g Ψ p.1 p.2) =ᶠ[𝓝 ((0 : ℝ), q)]
      fun p => thinTubeSliceMetric A C B p.1 p.2)
    (hCollar : ∀ q ∈ K, ∀ᶠ p in 𝓝 ((0 : ℝ), q),
      coordinateGeodesicCollarPullbackMetric g Ψ (collarCoordinatePoint p.1 p.2) =
        collarCoordinateMetric (coordinateGeodesicSlicePullbackMetric g Ψ) (collarCoordinatePoint p.1 p.2))
    (hA : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 0 (fun p : Param I J => A p.1 p.2 i j) (0, q))
    (hB : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 0 (fun p : Param I J => B p.1 p.2 i j) (0, q))
    (hC : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 0 (fun p : Param I J => C p.1 p.2 i j) (0, q))
    (hA₀ : ∀ q ∈ K, IsUnit (A 0 q).det) (hB₀ : ∀ q ∈ K, IsUnit (B 0 q).det) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ K, r ≠ 0 →
      (coordinateGeodesicSlicePullbackMetric g Ψ r q).PosDef ∧
      let h := collarCoordinateMetric (thinTubeSliceMetric A C B)
      δ < coordinateScalarCurvature h (coordinateChristoffel h) (collarCoordinatePoint r q) := by
  let G := coordinateGeodesicSlicePullbackMetric g Ψ
  let R (q : Slice I J) := coordinateScalarCurvature g (coordinateChristoffel g) (Ψ (0, q)).1
  have hR : ContinuousOn R K := by
    intro q hq
    have hG := (Matrix.isUnit_iff_isUnit_det _).mp (hPD q hq).self_of_nhds.isUnit
    have hSc' := coordinateScalarCurvature_continuousAt_of_contDiffAt g (Ψ (0, q)).1
      (fun i j => ((hg q hq).self_of_nhds i j).of_le (by simp)) hG
    have hΨ' : ContinuousAt (fun z : Slice I J => (Ψ (0, z)).1) q :=
      ((hΨ q hq).self_of_nhds.continuousAt.fst).comp (continuous_const.prodMk continuous_id).continuousAt
    have hComp : ContinuousAt R q := hSc'.tendsto.comp hΨ'.tendsto
    exact hComp.continuousWithinAt
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ K, δ < R q := by
    by_cases hK₀ : K.Nonempty
    · obtain ⟨q, hq, hMin⟩ := hK.exists_isMinOn hK₀ hR
      exact ⟨R q / 2, half_pos (hSc q hq), fun z hz => (half_lt_self (hSc q hq)).trans_le (hMin hz)⟩
    · exact ⟨1, zero_lt_one, fun q hq => (hK₀ ⟨q, hq⟩).elim⟩
  obtain ⟨δ, hδ, hδR⟩ := hδ
  refine ⟨δ, hδ, hK.eventually_forall_of_forall_eventually ?_⟩
  intro q hq
  have hΨq := hΨ q hq
  have hDet := thinTubeSliceMetric_eventually_isUnit_det_at A C B q (hA q hq) (hB q hq) (hC q hq) (hA₀ q hq) (hB₀ q hq)
  have hSliceDet : ∀ᶠ p in 𝓝 ((0 : ℝ), q), p.1 ≠ 0 → IsUnit (G p.1 p.2).det := by
    filter_upwards [hEq q hq, hDet] with p hp hDp hr
    change IsUnit (coordinateGeodesicSlicePullbackMetric g Ψ p.1 p.2).det
    rw [hp]
    exact hDp hr
  have hQPD := hPD q hq
  have hAt := (Matrix.isUnit_iff_isUnit_det _).mp hQPD.self_of_nhds.isUnit
  have hSym : ∀ᶠ y in 𝓝 (Ψ (0, q)).1, ∀ i j, g y i j = g y j i :=
    hQPD.mono fun y hy i j => by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hy.isHermitian.eq j) i
  have hCurv := coordinateGeodesicCollar_eventually_scalarCurvature_gt g Ψ q hDim
    (hΨq.self_of_nhds.of_le (by simp)) (fun i j => ((hg q hq).self_of_nhds i j).of_le (by simp))
    hAt hSym (hCollar q hq) hSliceDet (hδR q hq)
  let Z (p : Param I J) := collarCoordinatePoint p.1 p.2
  let P := collarCoordinateComponents (I := I ⊕ J)
  let p₀ := Z (0, q)
  have hP : Tendsto P (𝓝 p₀) (𝓝 (0, q)) := by
    have hp : P p₀ = (0, q) := collarCoordinateComponents_point 0 q
    rw [← hp]
    exact P.continuous.continuousAt
  have hZ : Continuous Z := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact continuous_fst
    | inr i => exact (continuous_apply i).comp continuous_snd
  let H := collarCoordinateMetric G
  let H' := collarCoordinateMetric (thinTubeSliceMetric A C B)
  have hHH' : H =ᶠ[𝓝 p₀] H' := by
    filter_upwards [hP.eventually (hEq q hq)] with z hz
    change G (P z).1 (P z).2 = thinTubeSliceMetric A C B (P z).1 (P z).2 at hz
    change fromBlocks _ _ _ (G (P z).1 (P z).2) = fromBlocks _ _ _ (thinTubeSliceMetric A C B (P z).1 (P z).2)
    rw [hz]
  have hAtP : Tendsto (fun p : Param I J => (Ψ p).1) (𝓝 (0, q)) (𝓝 (Ψ (0, q)).1) :=
    hΨq.self_of_nhds.continuousAt.fst
  have hZt : Tendsto Z (𝓝 (0, q)) (𝓝 p₀) := hZ.continuousAt
  filter_upwards [hCurv, hZt.eventually hHH'.eventuallyEq_nhds, hSliceDet, hΨq, hAtP.eventually hQPD]
    with p hc he hd hp hPos hr
  refine ⟨?_, ?_⟩
  · have hPull := coordinateGeodesicSlicePullbackMetric_eq_coordinateMetricPullback g Ψ p.1 p.2
      (hp.differentiableAt (by simp))
    change (G p.1 p.2).PosDef
    rw [show G p.1 p.2 = _ from hPull]
    exact coordinateMetricPullback_posDef_of_isUnit_det _ _ _ hPos (hPull ▸ hd hr)
  · change δ < coordinateScalarCurvature H' (coordinateChristoffel H') (Z p)
    rw [← coordinateScalarCurvature_metric_congr he]
    exact hc hr

end

end Uniruledness.AbelianCover
