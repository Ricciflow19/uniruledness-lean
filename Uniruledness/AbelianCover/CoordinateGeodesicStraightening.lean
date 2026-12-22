import Uniruledness.AbelianCover.CoordinateSurgeryCollarGlue

/-! Straightening the slices of the actual normal geodesic collar. -/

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
private abbrev roundMetric : V I → Matrix I I ℝ := conformalCoordinateMetric roundStereographicScale

theorem roundStereographicMetric_smoothAt (x : V I) (i j : I) :
    ContDiffAt ℝ ∞ (fun y => conformalCoordinateMetric roundStereographicScale y i j) x := by
  have hDen : ContDiff ℝ ∞ (quadraticRadialDenominator (I := I) 1) := by
    unfold quadraticRadialDenominator
    exact contDiff_const.add (ContDiff.sum fun k _ => (contDiff_apply ℝ _ k).pow 2)
  have hPos : 0 < quadraticRadialDenominator 1 x :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ => sq_nonneg (x k))
  have hS : ContDiffAt ℝ ∞ roundStereographicScale x :=
    contDiffAt_const.div (hDen.contDiffAt.pow 2) (pow_ne_zero 2 hPos.ne')
  exact hS.mul contDiffAt_const

set_option maxHeartbeats 2000000 in
/-- Small geodesic slices admit a PSC straightening to the round sphere
factor times the induced base metric. The slice is symmetric near the
anchor, so its cylinder can also be reflected. -/
theorem coordinateGeodesicSlice_eventually_exists_positive_straightening
    (g : V M → Matrix M M ℝ) (Ψ : Param I J → V M × V M) (z₀ : Slice I J)
    (b : V J → Matrix J J ℝ) (hDim : 1 < Fintype.card I)
    (hΨ : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ Ψ p)
    (hg : ∀ᶠ y in 𝓝 (Ψ (0, z₀)).1, ∀ a b, ContDiffAt ℝ ∞ (fun w => g w a b) y)
    (hPD : ∀ᶠ y in 𝓝 (Ψ (0, z₀)).1, (g y).PosDef)
    (hAngular₀ : ∀ᶠ z in 𝓝 z₀, ∀ i, coordinateGeodesicAngularDifferential Ψ i (0, z) = 0)
    (hMixed₀ : ∀ᶠ z in 𝓝 z₀, ∀ i j,
      fderiv ℝ (coordinateGeodesicAngularDifferential Ψ i) (0, z) (1, 0) ⬝ᵥ
        (g (Ψ (0, z)).1 *ᵥ coordinateGeodesicTangentDifferential Ψ j (0, z)) = 0)
    (hRound : ∀ᶠ z in 𝓝 z₀, ∀ i j,
      fderiv ℝ (coordinateGeodesicAngularDifferential Ψ i) (0, z) (1, 0) ⬝ᵥ
        (g (Ψ (0, z)).1 *ᵥ fderiv ℝ (coordinateGeodesicAngularDifferential Ψ j) (0, z) (1, 0)) =
        roundMetric (firstCoordinateProjection z) i j)
    (hBase : ∀ᶠ z in 𝓝 z₀, ∀ i j, coordinateGeodesicTangentDifferential Ψ i (0, z) ⬝ᵥ
      (g (Ψ (0, z)).1 *ᵥ coordinateGeodesicTangentDifferential Ψ j (0, z)) = b (secondCoordinateProjection z) i j)
    (hbPD : (b (secondCoordinateProjection z₀)).PosDef)
    (hbSmooth : ∀ i j, ContDiffAt ℝ ∞ (fun y => b y i j) (secondCoordinateProjection z₀))
    (hbSymm : ∀ y i j, b y i j = b y j i) :
    ∀ᶠ ρ in 𝓝 0, ρ ≠ 0 →
      let G := coordinateGeodesicSlicePullbackMetric g Ψ
      let P := productCoordinateMetric (fun x => ρ ^ 2 • roundMetric x) b
      (∀ᶠ z in 𝓝 z₀, ∀ i j, G ρ z i j = G ρ z j i) ∧
      ∃ (T : ℝ) (τ : ℝ → ℝ), 0 < T ∧ (∀ t ≤ 0, τ t = 0) ∧ (∀ t ≥ T, τ t = 1) ∧
        ∀ t, positiveSmoothCoordinateMetricAt
          (collarCoordinateMetric (fun s z => (1 - τ s) • G ρ z + τ s • P z)) (collarCoordinatePoint t z₀) := by
  let G := coordinateGeodesicSlicePullbackMetric g Ψ
  let a : V I → Matrix I I ℝ := roundMetric
  let x := firstCoordinateProjection z₀
  have hApos : (a x).PosDef := Matrix.PosDef.one.smul (roundStereographicScale_pos x)
  have hT : Tendsto (fun p : Param I J => (Ψ p).1) (𝓝 (0, z₀)) (𝓝 (Ψ (0, z₀)).1) :=
    hΨ.self_of_nhds.continuousAt.fst
  have hSymm : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ∀ i j, g (Ψ p).1 i j = g (Ψ p).1 j i :=
    (hT.eventually hPD).mono fun p hp i j => by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hp.isHermitian.eq j) i
  obtain ⟨A, C, B, hA, hC, hB, hEq, hBlocksSymm, hBT, hAT⟩ :=
    coordinateGeodesicSlicePullbackMetric_exists_thinTubeBlocks g Ψ z₀ hΨ (hT.eventually hg) hSymm hAngular₀ hMixed₀
  have hA₀ : ∀ᶠ z in 𝓝 z₀, A 0 z = a (firstCoordinateProjection z) := by
    filter_upwards [hAT, hRound] with z hz hr
    ext i j
    exact (hz i j).trans (hr i j)
  have hB₀ : ∀ᶠ z in 𝓝 z₀, B 0 z = b (secondCoordinateProjection z) := by
    filter_upwards [hBase] with z hz
    ext i j
    exact (hBT 0 z i j).trans (hz i j)
  have hDet := thinTubeSliceMetric_eventually_isUnit_det_at A C B z₀
    (fun i j => (hA i j).self_of_nhds.of_le (by simp))
    (fun i j => (hB i j).self_of_nhds.of_le (by simp))
    (fun i j => (hC i j).contDiffAt.of_le (by simp))
    (hA₀.self_of_nhds ▸ (Matrix.isUnit_iff_isUnit_det _).mp hApos.isUnit)
    (hB₀.self_of_nhds ▸ (Matrix.isUnit_iff_isUnit_det _).mp hbPD.isUnit)
  have hIncl : Tendsto (fun r : ℝ => (r, z₀)) (𝓝 0) (𝓝 (0, z₀)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hSlicePD : ∀ᶠ r in 𝓝 0, r ≠ 0 → (G r z₀).PosDef := by
    filter_upwards [hIncl.eventually hDet, hIncl.eventually hEq, hIncl.eventually hΨ,
      hIncl.eventually (hT.eventually hPD)] with r hr hEr hΨr hPDr hne
    have hPull := coordinateGeodesicSlicePullbackMetric_eq_coordinateMetricPullback g Ψ r z₀
      (hΨr.differentiableAt (by simp))
    have hD : IsUnit (G r z₀).det := by
      change IsUnit (coordinateGeodesicSlicePullbackMetric g Ψ r z₀).det
      rw [hEr]
      exact hr hne
    change (coordinateGeodesicSlicePullbackMetric g Ψ r z₀).PosDef
    rw [hPull]
    exact coordinateMetricPullback_posDef_of_isUnit_det g _ z₀ hPDr (hPull ▸ hD)
  have hSliceSymm : ∀ᶠ r in 𝓝 0, ∀ᶠ z in 𝓝 z₀, ∀ i j, G r z i j = G r z j i := by
    rw [nhds_prod_eq] at hSymm
    obtain ⟨_, hR, _, hU, hRU⟩ := eventually_prod_iff.mp hSymm
    filter_upwards [hR] with r hr
    filter_upwards [hU] with z hz i j
    exact coordinateMetricPair_symm (g (Ψ (r, z)).1) (hRU hr hz) _ _
  obtain ⟨β, hβ, hLt⟩ := exists_between (roundStereographicScalarCurvature_pos x hDim)
  have haSymm (y : V I) (i j : I) : a y i j = a y j i := by
    change (roundStereographicScale y • (1 : Matrix I I ℝ)) i j =
      (roundStereographicScale y • (1 : Matrix I I ℝ)) j i
    simp [Matrix.one_apply, eq_comm]
  have hStraight := thinTubeStraightening_eventually_exists_positiveSmooth_local_collar G A C B a b z₀ hβ
    hEq hSlicePD hA₀ hB₀ hBlocksSymm haSymm hbSymm hA
    (fun i j => .of_forall fun _ => (hC i j).contDiffAt) hB (roundStereographicMetric_smoothAt x)
    hbSmooth hApos hbPD hLt
  filter_upwards [hStraight, hSliceSymm] with r hr hSymmR hne
  obtain ⟨T, τ, hT, _, _, hInner, hOuter, hPos, _, _⟩ := hr hne
  exact ⟨hSymmR, T, τ, hT, hInner, hOuter, hPos⟩

end

end Uniruledness.AbelianCover
