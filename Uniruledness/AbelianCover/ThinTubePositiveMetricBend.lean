import Uniruledness.AbelianCover.ThinTubeBendingEstimate
import Uniruledness.AbelianCover.ThinTubePositiveBendProfile

/-!
# Bending thin coordinate tubes with positive scalar curvature
-/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V := I ⊕ J → ℝ

/-- Given a positive-curvature coordinate tube with a positive angular
limit, there is a smooth radial bend with exact cylindrical and linear
intervals and positive scalar curvature over the compact slice region.
The part of the bend used in the construction stays below a prescribed radius. -/
theorem thinTubeBending_exists_positiveScalarCurvature_profile_within
    (A : ℝ → V (I := I) (J := J) → Matrix I I ℝ) (C : ℝ → V (I := I) (J := J) → Matrix I J ℝ)
    (B : ℝ → V (I := I) (J := J) → Matrix J J ℝ)
    (a : (I → ℝ) → Matrix I I ℝ) (b : (J → ℝ) → Matrix J J ℝ)
    {K : Set (V (I := I) (J := J))} (hK : IsCompact K) {δ β Rcap : ℝ}
    (hδ : 0 < δ) (hβ : 0 < β) (hRcap : 0 < Rcap)
    (hA₀ : ∀ z, A 0 z = a (firstCoordinateProjection z))
    (hB₀ : ∀ z, B 0 z = b (secondCoordinateProjection z))
    (hASymm : ∀ t z i j, A t z i j = A t z j i) (hBSymm : ∀ t z i j, B t z i j = B t z j i)
    (hA : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => A z.1 z.2 i j) (0, q))
    (hC : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => C z.1 z.2 i j) (0, q))
    (hB : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => B z.1 z.2 i j) (0, q))
    (ha : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => a z i j) (firstCoordinateProjection q))
    (haDet : ∀ q ∈ K, IsUnit (a (firstCoordinateProjection q)).det)
    (hbDet : ∀ q ∈ K, IsUnit (b (secondCoordinateProjection q)).det)
    (hPos : ∀ q ∈ K, β < coordinateScalarCurvature a (coordinateChristoffel a) (firstCoordinateProjection q))
    (hOriginal : ∀ᶠ ρ in 𝓝 0, ∀ q ∈ K, 0 < ρ →
      let g := collarCoordinateMetric (thinTubeSliceMetric A C B)
      δ ≤ coordinateScalarCurvature g (coordinateChristoffel g) (collarCoordinatePoint ρ q)) :
    ∃ (S r₀ : ℝ) (r : ℝ → ℝ), 0 < r₀ ∧ r₀ < S ∧ ContDiff ℝ ∞ r ∧
      (∀ s, s ≤ r₀ → r s = r₀) ∧ (∀ s, S ≤ s → r s = r S + (s - S)) ∧
      (∀ s < 2 * S, 0 < r s ∧ r s < Rcap) ∧
      ∀ s < 2 * S, ∀ q ∈ K,
        let g := collarCoordinateMetric (fun t => thinTubeSliceMetric A C B (r t))
        0 < coordinateScalarCurvature g (coordinateChristoffel g) (collarCoordinatePoint s q) := by
  let M := (Fintype.card I : ℝ) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hEstimate := thinTubeBending_eventually_scalarCurvature_lower_bound A C B a b hK β hA₀ hB₀ hASymm hBSymm
    hA hC hB ha haDet hbDet hPos
  obtain ⟨Rmax, hMax, hNear⟩ := Metric.eventually_nhds_iff.mp (hEstimate.and hOriginal)
  obtain ⟨S, r₀, r, h₀, h₁, hr, hInner, hOuter, hRadius, hV, hPositive⟩ :=
    exists_smooth_thinTubeBend_profile hδ hβ hM (lt_min hMax hRcap)
  refine ⟨S, r₀, r, h₀, h₁, hr, hInner, hOuter, fun s hs => ?_, ?_⟩
  · exact ⟨(hRadius s hs).1, (hRadius s hs).2.trans_le (min_le_right _ _)⟩
  intro s hs q hq
  obtain ⟨hs₀, hs₁⟩ := hRadius s hs
  have hDist : dist (r s) 0 < Rmax := by
    simpa [Real.dist_eq, abs_of_pos hs₀] using hs₁.trans_le (min_le_left Rmax Rcap)
  obtain ⟨hBent, hReal⟩ := hNear hDist
  have hSpeed : |deriv r s| ≤ 1 := by rw [abs_of_nonneg (hV s).1]; exact (hV s).2
  have hEr := hBent q hq hs₀ r s rfl (hr.contDiffAt.of_le (by simp)) hSpeed δ (hReal q hq hs₀)
  exact (hPositive s).trans_le (by simpa only [M, mul_comm ((deriv r s)^2) δ] using hEr)

/-- Given a positive-curvature coordinate tube with a positive angular
limit, there is a smooth radial bend with exact cylindrical and linear
intervals and positive scalar curvature over the compact slice region. -/
theorem thinTubeBending_exists_positiveScalarCurvature_profile
    (A : ℝ → V (I := I) (J := J) → Matrix I I ℝ) (C : ℝ → V (I := I) (J := J) → Matrix I J ℝ)
    (B : ℝ → V (I := I) (J := J) → Matrix J J ℝ)
    (a : (I → ℝ) → Matrix I I ℝ) (b : (J → ℝ) → Matrix J J ℝ)
    {K : Set (V (I := I) (J := J))} (hK : IsCompact K) {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β)
    (hA₀ : ∀ z, A 0 z = a (firstCoordinateProjection z))
    (hB₀ : ∀ z, B 0 z = b (secondCoordinateProjection z))
    (hASymm : ∀ t z i j, A t z i j = A t z j i) (hBSymm : ∀ t z i j, B t z i j = B t z j i)
    (hA : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => A z.1 z.2 i j) (0, q))
    (hC : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => C z.1 z.2 i j) (0, q))
    (hB : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => B z.1 z.2 i j) (0, q))
    (ha : ∀ q ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => a z i j) (firstCoordinateProjection q))
    (haDet : ∀ q ∈ K, IsUnit (a (firstCoordinateProjection q)).det)
    (hbDet : ∀ q ∈ K, IsUnit (b (secondCoordinateProjection q)).det)
    (hPos : ∀ q ∈ K, β < coordinateScalarCurvature a (coordinateChristoffel a) (firstCoordinateProjection q))
    (hOriginal : ∀ᶠ ρ in 𝓝 0, ∀ q ∈ K, 0 < ρ →
      let g := collarCoordinateMetric (thinTubeSliceMetric A C B)
      δ ≤ coordinateScalarCurvature g (coordinateChristoffel g) (collarCoordinatePoint ρ q)) :
    ∃ (S r₀ : ℝ) (r : ℝ → ℝ), 0 < r₀ ∧ r₀ < S ∧ ContDiff ℝ ∞ r ∧
      (∀ s, s ≤ r₀ → r s = r₀) ∧ (∀ s, S ≤ s → r s = r S + (s - S)) ∧
      ∀ s < 2 * S, ∀ q ∈ K,
        let g := collarCoordinateMetric (fun t => thinTubeSliceMetric A C B (r t))
        0 < coordinateScalarCurvature g (coordinateChristoffel g) (collarCoordinatePoint s q) := by
  obtain ⟨S, r₀, r, h₀, h₁, hr, hInner, hOuter, _, hPos⟩ :=
    thinTubeBending_exists_positiveScalarCurvature_profile_within A C B a b hK hδ hβ zero_lt_one
      hA₀ hB₀ hASymm hBSymm hA hC hB ha haDet hbDet hPos hOriginal
  exact ⟨S, r₀, r, h₀, h₁, hr, hInner, hOuter, hPos⟩

end

end Uniruledness.AbelianCover
