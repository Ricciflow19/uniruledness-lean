import Uniruledness.AbelianCover.CoordinateGeodesicCollarPositiveScalar
import Uniruledness.AbelianCover.ThinTubePositiveMetricBend

/-! Bending thin metrics given only on a neighborhood of the chosen slice point. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Metric Set
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Slice (I J : Type*) := V (I ⊕ J)
private abbrev Param (I J : Type*) := ℝ × Slice I J
private abbrev Collar (J : Type*) := V (PUnit.{1} ⊕ J)

private def symmetricPart {K : Type*} (M : Matrix K K ℝ) : Matrix K K ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

private theorem symmetricPart_symm {K : Type*} (M : Matrix K K ℝ) (i j : K) :
    symmetricPart M i j = symmetricPart M j i := by
  simp only [symmetricPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

private theorem symmetricPart_eq {K : Type*} (M : Matrix K K ℝ) (hM : ∀ i j, M i j = M j i) :
    symmetricPart M = M := by
  ext i j
  simp only [symmetricPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, hM j i]
  ring

private theorem continuous_coordinateCollarPoint : Continuous (fun q : Param I J => collarCoordinatePoint q.1 q.2) := by
  apply continuous_pi
  intro k
  cases k with
  | inl l => exact continuous_fst
  | inr l => exact (continuous_apply l).comp continuous_snd

set_option maxHeartbeats 2100000 in
/-- Thin-tube bending needs only smoothness, the limiting block identities,
and the ambient scalar lower bound locally at the slice point. -/
theorem thinTubeBending_exists_positiveScalarCurvature_profile_at_within
    (A : ℝ → Slice I J → Matrix I I ℝ) (C : ℝ → Slice I J → Matrix I J ℝ)
    (B : ℝ → Slice I J → Matrix J J ℝ) (a : V I → Matrix I I ℝ) (b : V J → Matrix J J ℝ)
    (z₀ : Slice I J) {δ β Rcap : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (hRcap : 0 < Rcap)
    (hA₀ : ∀ᶠ z in 𝓝 z₀, A 0 z = a (firstCoordinateProjection z))
    (hB₀ : ∀ᶠ z in 𝓝 z₀, B 0 z = b (secondCoordinateProjection z))
    (haSymm : ∀ z i j, a z i j = a z j i)
    (hSymm : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), (∀ i j, A p.1 p.2 i j = A p.1 p.2 j i) ∧
      ∀ i j, B p.1 p.2 i j = B p.1 p.2 j i)
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun p : Param I J => A p.1 p.2 i j) (0, z₀))
    (hC : ∀ i j, ContDiffAt ℝ 2 (fun p : Param I J => C p.1 p.2 i j) (0, z₀))
    (hB : ∀ i j, ContDiffAt ℝ 2 (fun p : Param I J => B p.1 p.2 i j) (0, z₀))
    (ha : ∀ i j, ContDiffAt ℝ 2 (fun z => a z i j) (firstCoordinateProjection z₀))
    (haDet : IsUnit (a (firstCoordinateProjection z₀)).det)
    (hbDet : IsUnit (b (secondCoordinateProjection z₀)).det)
    (hPos : β < coordinateScalarCurvature a (coordinateChristoffel a) (firstCoordinateProjection z₀))
    (hOriginal : ∀ᶠ ρ in 𝓝 0, 0 < ρ →
      let h := collarCoordinateMetric (thinTubeSliceMetric A C B)
      δ ≤ coordinateScalarCurvature h (coordinateChristoffel h) (collarCoordinatePoint ρ z₀)) :
    ∃ (S r₀ : ℝ) (r : ℝ → ℝ), 0 < r₀ ∧ r₀ < S ∧ ContDiff ℝ ∞ r ∧
      (∀ s, s ≤ r₀ → r s = r₀) ∧ (∀ s, S ≤ s → r s = r S + (s - S)) ∧
      (∀ s < 2 * S, 0 < r s ∧ r s < Rcap) ∧
      ∀ s < 2 * S,
        let h := collarCoordinateMetric (fun t => thinTubeSliceMetric A C B (r t))
        0 < coordinateScalarCurvature h (coordinateChristoffel h) (collarCoordinatePoint s z₀) := by
  classical
  let b' (z : V J) := symmetricPart (b z)
  let A' (t : ℝ) (z : Slice I J) := if t = 0 then a (firstCoordinateProjection z) else symmetricPart (A t z)
  let B' (t : ℝ) (z : Slice I J) := if t = 0 then b' (secondCoordinateProjection z) else symmetricPart (B t z)
  have hA'S (t z i j) : A' t z i j = A' t z j i := by
    by_cases ht : t = 0
    · simpa only [A', ht, if_pos] using haSymm (firstCoordinateProjection z) i j
    · simpa only [A', ht, if_false] using symmetricPart_symm (A t z) i j
  have hB'S (t z i j) : B' t z i j = B' t z j i := by
    by_cases ht : t = 0
    · simpa only [B', b', ht, if_pos] using symmetricPart_symm (b (secondCoordinateProjection z)) i j
    · simpa only [B', ht, if_false] using symmetricPart_symm (B t z) i j
  have hT : Tendsto (Prod.snd : Param I J → Slice I J) (𝓝 (0, z₀)) (𝓝 z₀) := continuous_snd.continuousAt
  have hA' : (fun p : Param I J => A' p.1 p.2) =ᶠ[𝓝 (0, z₀)] fun p => A p.1 p.2 := by
    filter_upwards [hT.eventually hA₀, hSymm] with p hp hS
    by_cases hr : p.1 = 0
    · simpa only [A', hr, if_pos] using hp.symm
    · simpa only [A', hr, if_false] using symmetricPart_eq _ hS.1
  have hB' : (fun p : Param I J => B' p.1 p.2) =ᶠ[𝓝 (0, z₀)] fun p => B p.1 p.2 := by
    filter_upwards [hT.eventually hB₀, hSymm] with p hp hS
    by_cases hr : p.1 = 0
    · have hM : b (secondCoordinateProjection p.2) = B p.1 p.2 := by simpa only [hr] using hp.symm
      simpa only [B', b', hr, if_pos, hM] using symmetricPart_eq (B p.1 p.2) hS.2
    · simpa only [B', hr, if_false] using symmetricPart_eq _ hS.2
  have hb'Det : IsUnit (b' (secondCoordinateProjection z₀)).det := by
    have h0 := hB₀.self_of_nhds
    have hb' : b' (secondCoordinateProjection z₀) = b (secondCoordinateProjection z₀) := by
      change symmetricPart (b (secondCoordinateProjection z₀)) = b (secondCoordinateProjection z₀)
      rw [← h0]
      exact symmetricPart_eq _ hSymm.self_of_nhds.2
    rwa [hb']
  let G (p : Param I J) := thinTubeSliceMetric A C B p.1 p.2
  let G' (p : Param I J) := thinTubeSliceMetric A' C B' p.1 p.2
  have hEq : G =ᶠ[𝓝 (0, z₀)] G' := by
    filter_upwards [hA', hB'] with p ha hb
    change thinTubeSliceMetric A C B p.1 p.2 = thinTubeSliceMetric A' C B' p.1 p.2
    simp only [thinTubeSliceMetric, ha, hb]
  let Z := fun p : Param I J => collarCoordinatePoint p.1 p.2
  let L := collarCoordinateComponents (I := I ⊕ J)
  let h := collarCoordinateMetric (thinTubeSliceMetric A C B)
  let h' := collarCoordinateMetric (thinTubeSliceMetric A' C B')
  have hZ : Continuous Z := continuous_coordinateCollarPoint
  have hL : Tendsto L (𝓝 (Z (0, z₀))) (𝓝 (0, z₀)) := by
    simpa only [Z, L, collarCoordinateComponents_point] using L.continuous.continuousAt.tendsto (x := Z (0, z₀))
  have hEqH : h =ᶠ[𝓝 (Z (0, z₀))] h' := by
    filter_upwards [hL.eventually hEq] with p hp
    change fromBlocks _ _ _ (G (L p)) = fromBlocks _ _ _ (G' (L p))
    rw [hp]
  have hIncl : Continuous (fun r : ℝ => (r, z₀)) := continuous_id.prodMk continuous_const
  have hZT : Tendsto (fun r : ℝ => Z (r, z₀)) (𝓝 0) (𝓝 (Z (0, z₀))) :=
    (hZ.comp hIncl).continuousAt
  have hOrig' : ∀ᶠ r in 𝓝 0, ∀ z ∈ ({z₀} : Set (Slice I J)), 0 < r →
      δ ≤ coordinateScalarCurvature h' (coordinateChristoffel h') (collarCoordinatePoint r z) := by
    filter_upwards [hOriginal, hZT.eventually hEqH.eventuallyEq_nhds] with r hr he z hz hp
    rw [mem_singleton_iff.mp hz]
    change δ ≤ coordinateScalarCurvature h' (coordinateChristoffel h') (Z (r, z₀))
    rw [← coordinateScalarCurvature_metric_congr he]
    exact hr hp
  obtain ⟨σ, hσ, hEqRadius⟩ := Metric.eventually_nhds_iff.mp
    (hIncl.continuousAt.tendsto.eventually hEq.eventuallyEq_nhds)
  obtain ⟨S, r₀, r, h₀, h₁, hr, hInner, hOuter, hRadius, hPositive⟩ :=
    thinTubeBending_exists_positiveScalarCurvature_profile_within A' C B' a b' (K := {z₀})
      isCompact_singleton hδ hβ (lt_min hRcap hσ) (by simp [A']) (by simp [B']) hA'S hB'S
      (fun z hz i j => (mem_singleton_iff.mp hz).symm ▸ (hA i j).congr_of_eventuallyEq
        (hA'.mono fun p hp => congrFun (congrFun hp i) j)) (fun z hz i j => (mem_singleton_iff.mp hz).symm ▸ hC i j)
      (fun z hz i j => (mem_singleton_iff.mp hz).symm ▸ (hB i j).congr_of_eventuallyEq
        (hB'.mono fun p hp => congrFun (congrFun hp i) j))
      (fun z hz i j => (mem_singleton_iff.mp hz).symm ▸ ha i j)
      (fun z hz => (mem_singleton_iff.mp hz).symm ▸ haDet) (fun z hz => (mem_singleton_iff.mp hz).symm ▸ hb'Det)
      (fun z hz => (mem_singleton_iff.mp hz).symm ▸ hPos) hOrig'
  refine ⟨S, r₀, r, h₀, h₁, hr, hInner, hOuter, fun s hs => ?_, fun s hs => ?_⟩
  · exact ⟨(hRadius s hs).1, (hRadius s hs).2.trans_le (min_le_left _ _)⟩
  · have hRadius' := hRadius s hs
    have hDist : dist (r s) 0 < σ := by
      simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_pos hRadius'.1] using
        hRadius'.2.trans_le (min_le_right Rcap σ)
    let P : Collar (I ⊕ J) → Param I J := fun z => (r (L z).1, (L z).2)
    let X := collarCoordinateMetric (fun t => thinTubeSliceMetric A C B (r t))
    let Y := collarCoordinateMetric (fun t => thinTubeSliceMetric A' C B' (r t))
    have hP : Tendsto P (𝓝 (Z (s, z₀))) (𝓝 (r s, z₀)) := by
      have hCont : Continuous P := ((hr.continuous.comp (continuous_fst.comp L.continuous)).prodMk
        (continuous_snd.comp L.continuous))
      simpa only [P, L, Z, collarCoordinateComponents_point] using hCont.tendsto (Z (s, z₀))
    have hXY : X =ᶠ[𝓝 (Z (s, z₀))] Y := by
      filter_upwards [hP.eventually (hEqRadius hDist)] with p hp
      change fromBlocks _ _ _ (G (P p)) = fromBlocks _ _ _ (G' (P p))
      rw [hp]
    change 0 < coordinateScalarCurvature X (coordinateChristoffel X) (Z (s, z₀))
    rw [coordinateScalarCurvature_metric_congr hXY]
    exact hPositive s hs z₀ (mem_singleton z₀)

end

end Uniruledness.AbelianCover
