import Uniruledness.AbelianCover.ThinTubePositiveMetricBend
import Uniruledness.AbelianCover.ThinTubeSliceStraightening

/-! Common bend and straightening profiles for a finite surgery cover. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Metric Set
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Slice (I J : Type*) := V (I ⊕ J)
private abbrev Params (I J : Type*) := ℝ × Slice I J

set_option maxHeartbeats 1350000 in
/-- A compact finite surgery cover admits a single radius profile and
a single straightening profile at its chosen terminal radius. The
terminal radius can be required to lie below any positive cap threshold. -/
theorem thinTubeSurgery_family_exists_common_profiles {Λ : Type*} [Finite Λ]
    (A : Λ → ℝ → Slice I J → Matrix I I ℝ) (C : Λ → ℝ → Slice I J → Matrix I J ℝ)
    (B : Λ → ℝ → Slice I J → Matrix J J ℝ)
    (a : Λ → V I → Matrix I I ℝ) (b : Λ → V J → Matrix J J ℝ)
    (K : Λ → Set (Slice I J)) (hK : ∀ l, IsCompact (K l)) {δ β Rcap : ℝ}
    (hδ : 0 < δ) (hβ : 0 < β) (hRcap : 0 < Rcap)
    (hA₀ : ∀ l z, A l 0 z = a l (firstCoordinateProjection z))
    (hB₀ : ∀ l z, B l 0 z = b l (secondCoordinateProjection z))
    (hASymm : ∀ l t z i j, A l t z i j = A l t z j i)
    (hBSymm : ∀ l t z i j, B l t z i j = B l t z j i)
    (haSymm : ∀ l z i j, a l z i j = a l z j i) (hbSymm : ∀ l z i j, b l z i j = b l z j i)
    (hA : ∀ l, ∀ q ∈ K l, ∀ i j, ContDiffAt ℝ 2 (fun z : Params I J => A l z.1 z.2 i j) (0, q))
    (hC : ∀ l, ∀ q ∈ K l, ∀ i j, ContDiffAt ℝ 2 (fun z : Params I J => C l z.1 z.2 i j) (0, q))
    (hB : ∀ l, ∀ q ∈ K l, ∀ i j, ContDiffAt ℝ 2 (fun z : Params I J => B l z.1 z.2 i j) (0, q))
    (ha : ∀ l, ∀ q ∈ K l, ∀ i j, ContDiffAt ℝ 2 (fun z => a l z i j) (firstCoordinateProjection q))
    (hb : ∀ l, ∀ q ∈ K l, ∀ i j, ContDiffAt ℝ 2 (fun z => b l z i j) (secondCoordinateProjection q))
    (haDet : ∀ l, ∀ q ∈ K l, IsUnit (a l (firstCoordinateProjection q)).det)
    (hbDet : ∀ l, ∀ q ∈ K l, IsUnit (b l (secondCoordinateProjection q)).det)
    (hPos : ∀ l, ∀ q ∈ K l, β < coordinateScalarCurvature (a l) (coordinateChristoffel (a l)) (firstCoordinateProjection q))
    (hOriginal : ∀ l, ∀ᶠ ρ in 𝓝 0, ∀ q ∈ K l, 0 < ρ →
      let g := collarCoordinateMetric (thinTubeSliceMetric (A l) (C l) (B l))
      δ ≤ coordinateScalarCurvature g (coordinateChristoffel g) (collarCoordinatePoint ρ q)) :
    ∃ (S ρ T : ℝ) (r τ : ℝ → ℝ), 0 < ρ ∧ ρ < S ∧ 0 < T ∧ ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ τ ∧
      (∀ s ≤ ρ, r s = ρ) ∧ (∀ s ≥ S, r s = r S + (s - S)) ∧
      (∀ s < 2 * S, 0 < r s ∧ r s < Rcap) ∧
      (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ≤ 0, τ t = 0) ∧ (∀ t ≥ T, τ t = 1) ∧
      (∀ l, ∀ s < 2 * S, ∀ q ∈ K l,
        let g := collarCoordinateMetric (fun t => thinTubeSliceMetric (A l) (C l) (B l) (r t))
        0 < coordinateScalarCurvature g (coordinateChristoffel g) (collarCoordinatePoint s q)) ∧
      ∀ l s, ∀ q ∈ K l,
        let g := collarCoordinateMetric (fun t => thinTubeStraightenedSliceMetric (A l) (C l) (B l) (a l) (b l) (τ t) ρ)
        0 < coordinateScalarCurvature g (coordinateChristoffel g) (collarCoordinatePoint s q) := by
  have hStraight := thinTubeStraightening_family_eventually_exists_positiveScalarCurvature_collar
    A C B a b K hK hβ hA₀ hB₀ hASymm hBSymm haSymm hbSymm hA hC hB ha hb haDet hbDet hPos
  obtain ⟨σ, hσ, hNear⟩ := Metric.eventually_nhds_iff.mp hStraight
  obtain ⟨S, ρ, r, hρ, hS, hr, hInner, hOuter, hRadius, hBend⟩ :=
    thinTubeBending_family_exists_positiveScalarCurvature_profile_within A C B a b K hK hδ hβ
      (lt_min hRcap hσ) hA₀ hB₀ hASymm hBSymm hA hC hB ha haDet hbDet hPos hOriginal
  have hρS : ρ < 2 * S := by linarith
  have hSmall : ρ < min Rcap σ := by simpa only [hInner ρ le_rfl] using (hRadius ρ hρS).2
  have hDist : dist ρ 0 < σ := by
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_pos hρ] using hSmall.trans_le (min_le_right _ _)
  obtain ⟨T, τ, hT, hτ, hRange, hτInner, hτOuter, hPosStraight⟩ := hNear hDist hρ.ne'
  exact ⟨S, ρ, T, r, τ, hρ, hS, hT, hr, hτ, hInner, hOuter,
    fun s hs => ⟨(hRadius s hs).1, (hRadius s hs).2.trans_le (min_le_left _ _)⟩,
    hRange, hτInner, hτOuter, hBend, hPosStraight⟩

end

end Uniruledness.AbelianCover
