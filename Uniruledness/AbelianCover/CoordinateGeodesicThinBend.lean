import Uniruledness.AbelianCover.LocalThinTubePositiveBending

/-! Positive scalar curvature on a bent geodesic tube. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Metric Set
open scoped ContDiff Topology

noncomputable section

variable {M I J : Type*} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Slice (I J : Type*) := V (I ⊕ J)
private abbrev Param (I J : Type*) := ℝ × Slice I J
private abbrev Collar (J : Type*) := V (PUnit.{1} ⊕ J)

set_option maxHeartbeats 2200000 in
/-- A geodesic tube in a positive-scalar-curvature ambient metric admits a
positive-scalar-curvature bend with exact cylindrical and linear ends near a
slice point, provided its limiting angular metric is round. -/
theorem coordinateGeodesicThinTube_exists_positive_bend
    (g : V M → Matrix M M ℝ) (Ψ : Param I J → V M × V M) (z₀ : Slice I J)
    (b : V J → Matrix J J ℝ) (hDim : 1 < Fintype.card I)
    (hCard : Fintype.card (PUnit.{1} ⊕ (I ⊕ J)) = Fintype.card M)
    (hΨ : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ Ψ p)
    (hg : ∀ᶠ y in 𝓝 (Ψ (0, z₀)).1, ∀ a b, ContDiffAt ℝ ∞ (fun w => g w a b) y)
    (hG : IsUnit (g (Ψ (0, z₀)).1).det)
    (hSymm : ∀ᶠ y in 𝓝 (Ψ (0, z₀)).1, ∀ a b, g y a b = g y b a)
    (hAmbient : 0 < coordinateScalarCurvature g (coordinateChristoffel g) (Ψ (0, z₀)).1)
    (hCollar : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀),
      coordinateGeodesicCollarPullbackMetric g Ψ (collarCoordinatePoint p.1 p.2) =
        collarCoordinateMetric (coordinateGeodesicSlicePullbackMetric g Ψ) (collarCoordinatePoint p.1 p.2))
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
    (hbDet : IsUnit (b (secondCoordinateProjection z₀)).det) {Rcap : ℝ} (hRcap : 0 < Rcap) :
    ∃ (S r₀ : ℝ) (r : ℝ → ℝ), 0 < r₀ ∧ r₀ < S ∧ ContDiff ℝ ∞ r ∧
      (∀ s, s ≤ r₀ → r s = r₀) ∧ (∀ s, S ≤ s → r s = r S + (s - S)) ∧
      (∀ s < 2 * S, 0 < r s ∧ r s < Rcap) ∧
      ∀ s < 2 * S,
        let h := collarCoordinateMetric (fun t => coordinateGeodesicSlicePullbackMetric g Ψ (r t))
        IsUnit (coordinateGeodesicSlicePullbackMetric g Ψ (r s) z₀).det ∧
          0 < coordinateScalarCurvature h (coordinateChristoffel h) (collarCoordinatePoint s z₀) := by
  let a : V I → Matrix I I ℝ := conformalCoordinateMetric roundStereographicScale
  let G (p : Param I J) := coordinateGeodesicSlicePullbackMetric g Ψ p.1 p.2
  have hT : Tendsto (fun p : Param I J => (Ψ p).1) (𝓝 (0, z₀)) (𝓝 (Ψ (0, z₀)).1) :=
    hΨ.self_of_nhds.continuousAt.fst
  have hg' : ∀ᶠ p : Param I J in 𝓝 (0, z₀), ∀ a b, ContDiffAt ℝ ∞ (fun y => g y a b) (Ψ p).1 :=
    hT.eventually hg
  obtain ⟨A, C, B, hA, hC, hB, hEq, hABSymm, hBT, hAT⟩ :=
    coordinateGeodesicSlicePullbackMetric_exists_thinTubeBlocks g Ψ z₀ hΨ hg' (hT.eventually hSymm) hAngular₀ hMixed₀
  let G' (p : Param I J) := thinTubeSliceMetric A C B p.1 p.2
  have hEq' : G =ᶠ[𝓝 ((0 : ℝ), z₀)] G' := hEq
  have hA₀ : ∀ᶠ z in 𝓝 z₀, A 0 z = a (firstCoordinateProjection z) := by
    filter_upwards [hAT, hRound] with z hz hz'
    ext i j
    exact (hz i j).trans (hz' i j)
  have hB₀ : ∀ᶠ z in 𝓝 z₀, B 0 z = b (secondCoordinateProjection z) := by
    filter_upwards [hBase] with z hz
    ext i j
    exact (hBT 0 z i j).trans (hz i j)
  have hADet : IsUnit (a (firstCoordinateProjection z₀)).det :=
    conformalCoordinateMetric_isUnit_det _ _ (roundStereographicScale_pos (firstCoordinateProjection z₀)).ne'
  have hDet := thinTubeSliceMetric_eventually_isUnit_det_at A C B z₀
    (fun i j => (hA i j).self_of_nhds.of_le (by simp)) (fun i j => (hB i j).self_of_nhds.of_le (by simp))
    (fun i j => ((hC i j).of_le (by simp)).contDiffAt)
    (hA₀.self_of_nhds.symm ▸ hADet) (hB₀.self_of_nhds.symm ▸ hbDet)
  have hDetG : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), p.1 ≠ 0 → IsUnit (G p).det := by
    filter_upwards [hEq', hDet] with p he hd hr
    rw [he]
    exact hd hr
  obtain ⟨δ, hδ, hδ'⟩ := exists_between hAmbient
  obtain ⟨β, hβ, hβ'⟩ := exists_between (roundStereographicScalarCurvature_pos (firstCoordinateProjection z₀) hDim)
  have hOrig := coordinateGeodesicCollar_eventually_scalarCurvature_gt g Ψ z₀ hCard
    (hΨ.self_of_nhds.of_le (by simp)) (fun i j => (hg.self_of_nhds i j).of_le (by simp)) hG hSymm hCollar hDetG hδ'
  let P := collarCoordinateComponents (I := I ⊕ J)
  let Z (p : Param I J) := collarCoordinatePoint p.1 p.2
  let H := collarCoordinateMetric (coordinateGeodesicSlicePullbackMetric g Ψ)
  let H' := collarCoordinateMetric (thinTubeSliceMetric A C B)
  have hP (p : Param I J) : P (Z p) = p := collarCoordinateComponents_point p.1 p.2
  have hZ : Continuous Z := by
    apply continuous_pi
    intro i
    cases i with
    | inl k => exact continuous_fst
    | inr k => exact (continuous_apply k).comp continuous_snd
  have hT0 : Tendsto P (𝓝 (Z (0, z₀))) (𝓝 (0, z₀)) := by
    simpa only [hP] using P.continuous.continuousAt.tendsto (x := Z (0, z₀))
  have hEqH : H =ᶠ[𝓝 (Z (0, z₀))] H' := by
    filter_upwards [hT0.eventually hEq'] with y hy
    change fromBlocks _ _ _ (G (P y)) = fromBlocks _ _ _ (G' (P y))
    rw [hy]
  have hInc : Continuous (fun r : ℝ => (r, z₀)) := continuous_id.prodMk continuous_const
  have hZt : Tendsto (fun r : ℝ => Z (r, z₀)) (𝓝 0) (𝓝 (Z (0, z₀))) :=
    (hZ.comp hInc).continuousAt
  have hOrig' : ∀ᶠ r in 𝓝 0, 0 < r →
      δ ≤ coordinateScalarCurvature H' (coordinateChristoffel H') (collarCoordinatePoint r z₀) := by
    filter_upwards [hInc.continuousAt.tendsto.eventually hOrig, hZt.eventually hEqH.eventuallyEq_nhds] with r hr he hr₀
    change δ ≤ coordinateScalarCurvature H' (coordinateChristoffel H') (Z (r, z₀))
    rw [← coordinateScalarCurvature_metric_congr he]
    exact (hr hr₀.ne').le
  obtain ⟨σ, hσ, hRadEq⟩ := Metric.eventually_nhds_iff.mp
    (hInc.continuousAt.tendsto.eventually (hEq'.eventuallyEq_nhds.and hDetG))
  obtain ⟨S, r₀, r, h₀, h₁, hr, hInner, hOuter, hRadius, hPositive⟩ :=
    thinTubeBending_exists_positiveScalarCurvature_profile_at_within A C B a b z₀ hδ hβ
      (lt_min hRcap hσ) hA₀ hB₀ (fun z i j => by simp [a, conformalCoordinateMetric, Matrix.one_apply, eq_comm])
      hABSymm (fun i j => (hA i j).self_of_nhds.of_le (by simp))
      (fun i j => ((hC i j).of_le (by simp)).contDiffAt) (fun i j => (hB i j).self_of_nhds.of_le (by simp))
      (fun i j => roundStereographicMetric_contDiffAt i j (firstCoordinateProjection z₀)) hADet hbDet hβ' hOrig'
  refine ⟨S, r₀, r, h₀, h₁, hr, hInner, hOuter, fun s hs => ?_, fun s hs => ?_⟩
  · exact ⟨(hRadius s hs).1, (hRadius s hs).2.trans_le (min_le_left _ _)⟩
  · have hR := hRadius s hs
    have hDist : dist (r s) 0 < σ := by
      simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_pos hR.1] using hR.2.trans_le (min_le_right Rcap σ)
    let Q : Collar (I ⊕ J) → Param I J := fun y => (r (P y).1, (P y).2)
    let X := collarCoordinateMetric (fun t => coordinateGeodesicSlicePullbackMetric g Ψ (r t))
    let Y := collarCoordinateMetric (fun t => thinTubeSliceMetric A C B (r t))
    have hQT : Tendsto Q (𝓝 (Z (s, z₀))) (𝓝 (r s, z₀)) := by
      have hQ : Continuous Q := ((hr.continuous.comp (continuous_fst.comp P.continuous)).prodMk
        (continuous_snd.comp P.continuous))
      simpa only [Q, hP] using hQ.tendsto (Z (s, z₀))
    have hXY : X =ᶠ[𝓝 (Z (s, z₀))] Y := by
      filter_upwards [hQT.eventually (hRadEq hDist).1] with y hy
      change fromBlocks _ _ _ (G (Q y)) = fromBlocks _ _ _ (G' (Q y))
      rw [hy]
    refine ⟨(hRadEq hDist).2 hR.1.ne', ?_⟩
    change 0 < coordinateScalarCurvature X (coordinateChristoffel X) (Z (s, z₀))
    rw [coordinateScalarCurvature_metric_congr hXY]
    exact hPositive s hs

end

end Uniruledness.AbelianCover
