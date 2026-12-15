import Uniruledness.AbelianCover.CoordinateGeodesicBentMetric

/-! A smooth positive-scalar-curvature geodesic bend, with its two overlap metrics. -/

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
/-- A local geodesic surgery collar carries a smooth positive definite PSC
metric, equal to the cylindrical metric at the inner end and to a radial
translation of the original metric on the outer overlap. -/
theorem exists_coordinateGeodesicSurgeryCollar
    (g : V M → Matrix M M ℝ) (Ψ : Param I J → V M × V M) (z₀ : Slice I J)
    (b : V J → Matrix J J ℝ) (hDim : 1 < Fintype.card I)
    (hCard : Fintype.card (PUnit.{1} ⊕ (I ⊕ J)) = Fintype.card M)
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
    (hbDet : IsUnit (b (secondCoordinateProjection z₀)).det) {Rcap : ℝ} (hRcap : 0 < Rcap) :
    ∃ (S r₀ : ℝ) (r : ℝ → ℝ), 0 < r₀ ∧ r₀ < S ∧ ContDiff ℝ ∞ r ∧
      (∀ s, s ≤ r₀ → r s = r₀) ∧ (∀ s, S ≤ s → r s = r S + (s - S)) ∧
      (∀ s < 2 * S, 0 < r s ∧ r s < Rcap) ∧
      let h := collarCoordinateMetric (fun t => coordinateGeodesicSlicePullbackMetric g Ψ (r t))
      (∀ s < 2 * S, positiveSmoothCoordinateMetricAt h (collarCoordinatePoint s z₀)) ∧
      (∀ s ≤ r₀, ∀ z, h (collarCoordinatePoint s z) =
        collarCoordinateMetric (fun _ => coordinateGeodesicSlicePullbackMetric g Ψ r₀) (collarCoordinatePoint s z)) ∧
      ∀ s ∈ Ioo S (2 * S), h =ᶠ[𝓝 (collarCoordinatePoint s z₀)]
        coordinateMetricPullback (coordinateGeodesicCollarPullbackMetric g Ψ) (coordinateCollarRadialShift (r S - S)) := by
  let Z (p : Param I J) := collarCoordinatePoint p.1 p.2
  let P := collarCoordinateComponents (I := I ⊕ J)
  let hOld := coordinateGeodesicCollarPullbackMetric g Ψ
  let hColl := collarCoordinateMetric (coordinateGeodesicSlicePullbackMetric g Ψ)
  have hG : IsUnit (g (Ψ (0, z₀)).1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hPD.self_of_nhds.isUnit
  have hSymm : ∀ᶠ y in 𝓝 (Ψ (0, z₀)).1, ∀ i j, g y i j = g y j i :=
    hPD.mono fun y hy i j => by
      have h := congrFun (congrFun hy.isHermitian.eq j) i
      simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  have hT : Tendsto (fun p : Param I J => (Ψ p).1) (𝓝 (0, z₀)) (𝓝 (Ψ (0, z₀)).1) :=
    hΨ.self_of_nhds.continuousAt.fst
  have hEq : hOld ∘ Z =ᶠ[𝓝 ((0 : ℝ), z₀)] hColl ∘ Z := hCollar
  have hIncl : Continuous (fun ρ : ℝ => (ρ, z₀)) := continuous_id.prodMk continuous_const
  obtain ⟨σ, hσ, hNear⟩ := Metric.eventually_nhds_iff.mp (hIncl.continuousAt.tendsto.eventually
    (hΨ.and ((hT.eventually hg).and ((hT.eventually hPD).and hEq.eventuallyEq_nhds))))
  obtain ⟨S, r₀, r, h₀, h₁, hr, hInner, hOuter, hRadius, hScalar⟩ :=
    coordinateGeodesicThinTube_exists_positive_bend g Ψ z₀ b hDim hCard hΨ hg hG hSymm hAmbient hCollar
      hAngular₀ hMixed₀ hRound hBase hbDet (lt_min hRcap hσ)
  have hDist (s : ℝ) (hs : s < 2 * S) : dist (r s) 0 < σ := by
    have hR := hRadius s hs
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_pos hR.1] using hR.2.trans_le (min_le_right Rcap σ)
  let h := collarCoordinateMetric (fun t => coordinateGeodesicSlicePullbackMetric g Ψ (r t))
  refine ⟨S, r₀, r, h₀, h₁, hr, hInner, hOuter,
    fun s hs => ⟨(hRadius s hs).1, (hRadius s hs).2.trans_le (min_le_left _ _)⟩, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨hΨs, hgs, hPDs, _⟩ := hNear (hDist s hs)
    obtain ⟨hDet, hSc⟩ := hScalar s hs
    exact coordinateGeodesicBentCollar_positiveSmoothAt g Ψ r s z₀ hr.contDiffAt hΨs hgs hPDs hDet hSc
  · intro s hs z
    exact coordinateBentCollar_eq_cylinder (coordinateGeodesicSlicePullbackMetric g Ψ) r s r₀ z (hInner s hs)
  · intro s hs
    let d := r S - S
    let K := coordinateCollarRadialShift (J := I ⊕ J) d
    have hR (u : ℝ) (hu : S ≤ u) : r u = u + d := by
      rw [hOuter u hu]
      dsimp [d]
      ring
    have hPr (p : Param I J) : P (Z p) = p := collarCoordinateComponents_point p.1 p.2
    have hZn (p : Collar (I ⊕ J)) : Z (P p) = p := by
      funext i
      cases i with
      | inl k => cases k; rfl
      | inr k => rfl
    have hShift (y : Collar (I ⊕ J)) : P (K y) = ((P y).1 + d, (P y).2) := by
      change P (Z ((P y).1 + d, (P y).2)) = ((P y).1 + d, (P y).2)
      exact hPr ((P y).1 + d, (P y).2)
    have hK : Continuous K := by
      have hZ : Continuous Z := by
        apply continuous_pi
        intro i
        cases i with
        | inl k => exact continuous_fst
        | inr k => exact (continuous_apply k).comp continuous_snd
      exact hZ.comp (((continuous_fst.comp P.continuous).add continuous_const).prodMk
        (continuous_snd.comp P.continuous))
    have hP : Tendsto (P ∘ K) (𝓝 (Z (s, z₀))) (𝓝 (r s, z₀)) := by
      have hPK : (P ∘ K) (Z (s, z₀)) = (r s, z₀) := by
        rw [Function.comp_apply, hShift, hPr, hR s hs.1.le]
      rw [← hPK]
      exact (P.continuous.comp hK).continuousAt
    have hAbove : S < (P (Z (s, z₀))).1 := by simpa only [hPr] using hs.1
    have hOuterGerm := (P.continuous.continuousAt.fst).eventually (isOpen_Ioi.eventually_mem hAbove)
    have hOverlap := hP.eventually (hNear (hDist s hs.2)).2.2.2
    change h =ᶠ[𝓝 (Z (s, z₀))] coordinateMetricPullback hOld K
    filter_upwards [hOuterGerm, hOverlap] with y hy hEqy
    have hOldEq : hOld (K y) = hColl (K y) := by
      change hOld (Z (P (K y))) = hColl (Z (P (K y))) at hEqy
      rwa [hZn] at hEqy
    have hPull := coordinateMetricPullback_radialShift hOld d y
    change h y = coordinateMetricPullback hOld (coordinateCollarRadialShift d) y
    rw [hPull]
    change h y = hOld (K y)
    rw [hOldEq]
    change fromBlocks _ _ _ (coordinateGeodesicSlicePullbackMetric g Ψ (r (P y).1) (P y).2) =
      fromBlocks _ _ _ (coordinateGeodesicSlicePullbackMetric g Ψ (P (K y)).1 (P (K y)).2)
    rw [hShift, hR _ (le_of_lt hy)]

end

end Uniruledness.AbelianCover
