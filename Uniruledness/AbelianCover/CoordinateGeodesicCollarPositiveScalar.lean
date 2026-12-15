import Uniruledness.AbelianCover.CoordinateGeodesicThinSliceCurvature
import Uniruledness.AbelianCover.CoordinatePullbackPositiveScalarCurvature

/-! Ambient positive scalar curvature in geodesic collar coordinates. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {M I J : Type*} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Slice (I J : Type*) := V (I ⊕ J)
private abbrev Param (I J : Type*) := ℝ × Slice I J
private abbrev Collar (J : Type*) := V (PUnit.{1} ⊕ J)

/-- A nonsingular limiting angular block and base block give nonsingular
thin slices at small nonzero radii. -/
theorem thinTubeSliceMetric_eventually_isUnit_det_at
    (A : ℝ → Slice I J → Matrix I I ℝ) (C : ℝ → Slice I J → Matrix I J ℝ)
    (B : ℝ → Slice I J → Matrix J J ℝ) (z₀ : Slice I J)
    (hA : ∀ i j, ContDiffAt ℝ 0 (fun p : Param I J => A p.1 p.2 i j) (0, z₀))
    (hB : ∀ i j, ContDiffAt ℝ 0 (fun p : Param I J => B p.1 p.2 i j) (0, z₀))
    (hC : ∀ i j, ContDiffAt ℝ 0 (fun p : Param I J => C p.1 p.2 i j) (0, z₀))
    (hA₀ : IsUnit (A 0 z₀).det) (hB₀ : IsUnit (B 0 z₀).det) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), p.1 ≠ 0 → IsUnit (thinTubeSliceMetric A C B p.1 p.2).det := by
  let G (p : Param I J) := thinTubeNormalizedSliceMetric A C B p (thinTubeNormalizedSlicePoint p.2)
  have hAnchor : G = fun p => fromBlocks (A p.1 p.2) (p.1 • C p.1 p.2)
      (p.1 • (C p.1 p.2)ᵀ) (B p.1 p.2) :=
    funext fun p => thinTubeNormalizedSliceMetric_at_anchor A C B p.1 p.2
  have hG (i j : I ⊕ J) : ContDiffAt ℝ 0 (fun p => G p i j) (0, z₀) := by
    rw [hAnchor]
    rcases i with i | i <;> rcases j with j | j
    · exact hA i j
    · exact contDiffAt_fst.mul (hC i j)
    · exact contDiffAt_fst.mul (hC j i)
    · exact hB i j
  have hUnit : IsUnit (G (0, z₀)).det := by
    simp only [G, thinTubeNormalizedSliceMetric_at_anchor, zero_smul, Matrix.det_fromBlocks_zero₂₁]
    exact hA₀.mul hB₀
  have hNear : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), (G p).det ≠ 0 :=
    (coordinateMatrixDet_contDiffAt hG).continuousAt.eventually
      (isOpen_compl_singleton.eventually_mem (isUnit_iff_ne_zero.mp hUnit))
  exact hNear.mono fun p hp hr => thinTubeSliceMetric_isUnit_det_of_normalized A C B p.1 p.2 hr
    (isUnit_iff_ne_zero.mpr hp)

omit [DecidableEq M] in
/-- The metric of the geodesic collar is the coordinate pullback by the
position projection of the variation. -/
theorem coordinateGeodesicCollarPullbackMetric_eq_coordinateMetricPullback
    (g : V M → Matrix M M ℝ) (Ψ : ℝ × V J → V M × V M) :
    coordinateGeodesicCollarPullbackMetric g Ψ =
      coordinateMetricPullback g (fun z => (Ψ (collarCoordinateComponents z)).1) := by
  funext z
  ext i j
  exact (coordinateMetricPullback_apply g (fun z => (Ψ (collarCoordinateComponents z)).1) z i j).symm

set_option maxHeartbeats 1500000 in
/-- The actual geodesic collar retains an ambient strict scalar curvature
lower bound at its small nonsingular positive radii. -/
theorem coordinateGeodesicCollar_eventually_scalarCurvature_gt
    (g : V M → Matrix M M ℝ) (Ψ : ℝ × V J → V M × V M) (z₀ : V J)
    (hDim : Fintype.card (PUnit.{1} ⊕ J) = Fintype.card M)
    (hΨ : ContDiffAt ℝ 3 Ψ (0, z₀))
    (hg : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) (Ψ (0, z₀)).1)
    (hG : IsUnit (g (Ψ (0, z₀)).1).det)
    (hSymm : ∀ᶠ y in 𝓝 (Ψ (0, z₀)).1, ∀ a b, g y a b = g y b a)
    (hCollar : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀),
      coordinateGeodesicCollarPullbackMetric g Ψ (collarCoordinatePoint p.1 p.2) =
        collarCoordinateMetric (coordinateGeodesicSlicePullbackMetric g Ψ) (collarCoordinatePoint p.1 p.2))
    (hSliceDet : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), p.1 ≠ 0 →
      IsUnit (coordinateGeodesicSlicePullbackMetric g Ψ p.1 p.2).det)
    {δ : ℝ} (hScalar : δ < coordinateScalarCurvature g (coordinateChristoffel g) (Ψ (0, z₀)).1) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), p.1 ≠ 0 →
      let h := collarCoordinateMetric (coordinateGeodesicSlicePullbackMetric g Ψ)
      δ < coordinateScalarCurvature h (coordinateChristoffel h) (collarCoordinatePoint p.1 p.2) := by
  let C := collarCoordinateComponents (I := J)
  let Z (p : ℝ × V J) := collarCoordinatePoint p.1 p.2
  let f : Collar J → V M := fun z => (Ψ (C z)).1
  let h := collarCoordinateMetric (coordinateGeodesicSlicePullbackMetric g Ψ)
  let zc := Z (0, z₀)
  have hC (p : ℝ × V J) : C (Z p) = p := collarCoordinateComponents_point p.1 p.2
  have hZ (z : Collar J) : Z (C z) = z := by
    funext i
    cases i with
    | inl k => cases k; rfl
    | inr k => rfl
  have hF₀ : f zc = (Ψ (0, z₀)).1 := by simp only [f, zc, hC]
  have hf : ContDiffAt ℝ 3 f zc := by
    have hΨ' : ContDiffAt ℝ 3 Ψ (C zc) := by simpa only [zc, hC] using hΨ
    exact (hΨ'.comp zc C.contDiff.contDiffAt).fst
  have hEq : coordinateMetricPullback g f =ᶠ[𝓝 zc] h := by
    have hT : Tendsto C (𝓝 zc) (𝓝 (0, z₀)) := by
      simpa only [zc, hC] using C.continuous.continuousAt.tendsto (x := zc)
    filter_upwards [hT.eventually hCollar] with z hz
    change coordinateGeodesicCollarPullbackMetric g Ψ (Z (C z)) = h (Z (C z)) at hz
    rwa [hZ, coordinateGeodesicCollarPullbackMetric_eq_coordinateMetricPullback] at hz
  have hZcont : Continuous Z := by
    apply continuous_pi
    intro i
    cases i with
    | inl k => exact continuous_fst
    | inr k => exact (continuous_apply k).comp continuous_snd
  have hZt : Tendsto Z (𝓝 (0, z₀)) (𝓝 zc) := hZcont.continuousAt
  have hBelow := coordinateScalarCurvature_pullback_eventually_gt g f zc hDim hf
    (by simpa only [hF₀] using hg) (by simpa only [hF₀] using hG)
    (by simpa only [hF₀] using hSymm) (by simpa only [hF₀] using hScalar)
  filter_upwards [hZt.eventually hBelow, hZt.eventually hEq.eventuallyEq_nhds, hSliceDet] with p hp hEqp hDp hr
  have hDetH : IsUnit (h (Z p)).det := by
    change IsUnit (Matrix.fromBlocks (1 : Matrix PUnit.{1} PUnit.{1} ℝ) 0 0
      (coordinateGeodesicSlicePullbackMetric g Ψ (C (Z p)).1 (C (Z p)).2)).det
    simpa only [hC, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] using hDp hr
  have hPDet : IsUnit (coordinateMetricPullback g f (Z p)).det := by
    rw [hEqp.self_of_nhds]
    exact hDetH
  change δ < coordinateScalarCurvature h (coordinateChristoffel h) (Z p)
  rw [← coordinateScalarCurvature_metric_congr hEqp]
  exact hp hPDet

end

end Uniruledness.AbelianCover
