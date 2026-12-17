import Uniruledness.AbelianCover.CoordinateGeodesicStraightening

/-! Attaching an exact round product end to the bent geodesic collar. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Metric Set
open scoped ContDiff Topology

noncomputable section

variable {M I J : Type*} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Slice (I J : Type*) := V (I ⊕ J)
private abbrev Param (I J : Type*) := ℝ × Slice I J
private abbrev Indices (J : Type*) := PUnit.{1} ⊕ J

set_option maxHeartbeats 1300000 in
/-- The same small radius can be used for the geodesic bend and the
straightening. Their union has the original metric on its outer overlap
and an exact round product on the inner overlap. -/
theorem exists_coordinateGeodesicStraightenedCollar
    (g : V M → Matrix M M ℝ) (Ψ : Param I J → V M × V M) (z₀ : Slice I J)
    (b : V J → Matrix J J ℝ) (hDim : 1 < Fintype.card I)
    (hCard : Fintype.card (Indices (I ⊕ J)) = Fintype.card M)
    (hΨ : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ Ψ p)
    (hg : ∀ᶠ y in 𝓝 (Ψ (0, z₀)).1, ∀ a b, ContDiffAt ℝ ∞ (fun w => g w a b) y)
    (hPD : ∀ᶠ y in 𝓝 (Ψ (0, z₀)).1, (g y).PosDef)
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
    (hbPD : (b (secondCoordinateProjection z₀)).PosDef)
    (hbSmooth : ∀ i j, ContDiffAt ℝ ∞ (fun y => b y i j) (secondCoordinateProjection z₀))
    (hbSymm : ∀ y i j, b y i j = b y j i) {Rcap : ℝ} (hRcap : 0 < Rcap) :
    ∃ (S ρ T d : ℝ) (H : V (Indices (I ⊕ J)) → Matrix (Indices (I ⊕ J)) (Indices (I ⊕ J)) ℝ),
      0 < ρ ∧ ρ < S ∧ ρ < Rcap ∧ 0 < T ∧
      (∀ s < 2 * S, positiveSmoothCoordinateMetricAt H (collarCoordinatePoint s z₀)) ∧
      (∀ s ∈ Ioo S (2 * S), H =ᶠ[𝓝 (collarCoordinatePoint s z₀)]
        coordinateMetricPullback (coordinateGeodesicCollarPullbackMetric g Ψ) (coordinateCollarRadialShift d)) ∧
      ∀ s < -T, H =ᶠ[𝓝 (collarCoordinatePoint s z₀)] collarCoordinateMetric
        (fun _ => productCoordinateMetric (fun x => ρ ^ 2 • conformalCoordinateMetric roundStereographicScale x) b) := by
  have hStraight := coordinateGeodesicSlice_eventually_exists_positive_straightening g Ψ z₀ b hDim hΨ hg hPD
    hAngular₀ hMixed₀ hRound hBase hbPD hbSmooth hbSymm
  obtain ⟨δ, hδ, hNear⟩ := Metric.eventually_nhds_iff.mp hStraight
  obtain ⟨S, ρ, r, hρ, hS, _, hInner, _, hRadius, hBend, _, hOuter⟩ :=
    exists_coordinateGeodesicSurgeryCollar g Ψ z₀ b hDim hCard hΨ hg hPD hAmbient hCollar hAngular₀ hMixed₀
      hRound hBase ((Matrix.isUnit_iff_isUnit_det _).mp hbPD.isUnit) (lt_min hRcap hδ)
  have hρS : ρ < 2 * S := by linarith
  have hCap : ρ < min Rcap δ := by simpa only [hInner ρ le_rfl] using (hRadius ρ hρS).2
  have hDist : dist ρ 0 < δ := by
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_pos hρ] using hCap.trans_le (min_le_right _ _)
  obtain ⟨hG, T, τ, hT, hτInner, hτOuter, hPos⟩ := hNear hDist hρ.ne'
  let P := productCoordinateMetric (fun x : V I => ρ ^ 2 • conformalCoordinateMetric roundStereographicScale x) b
  have hP : ∀ᶠ z in 𝓝 z₀, ∀ i j, P z i j = P z j i := .of_forall fun z i j => by
    rcases i with i | i <;> rcases j with j | j
    · simp [P, productCoordinateMetric, conformalCoordinateMetric, Matrix.one_apply, eq_comm]
    · rfl
    · rfl
    · exact hbSymm (secondCoordinateProjection z) i j
  obtain ⟨H, hH, hHO, hHI⟩ := exists_coordinateSurgeryCollar_glue_straightening
    (coordinateGeodesicSlicePullbackMetric g Ψ) P z₀ (coordinateGeodesicCollarPullbackMetric g Ψ)
    S ρ T r τ hρ hS hT hInner hτInner hτOuter hG hP hBend hOuter hPos
  exact ⟨S, ρ, T, r S - S, H, hρ, hS, hCap.trans_le (min_le_left _ _), hT, hH, hHO, hHI⟩

end

end Uniruledness.AbelianCover
