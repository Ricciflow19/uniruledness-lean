import Uniruledness.AbelianCover.CompactGeodesicCollarPositive
import Uniruledness.AbelianCover.CoordinateGeodesicStraightening
import Uniruledness.AbelianCover.ThinTubeSurgeryProfiles

/-! Shared surgery profiles for finite compact covers of actual geodesic tubes. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Metric Set
open scoped ContDiff Topology

noncomputable section

variable {M I J : Type*} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Slice (I J : Type*) := V (I ⊕ J)
private abbrev Param (I J : Type*) := ℝ × Slice I J

set_option maxHeartbeats 3900000 in
/-- One radius and one straightening profile serve all compact charts
of a finite cover by actual geodesic tubes. The resulting collars
are smooth and PSC and have the prescribed metric germs on both ends. -/
theorem coordinateGeodesicSurgery_family_exists_common_profiles {Λ : Type*} [Finite Λ]
    (g : Λ → V M → Matrix M M ℝ) (Ψ : Λ → Param I J → V M × V M)
    (b : Λ → V J → Matrix J J ℝ) (K : Λ → Set (Slice I J)) (hK : ∀ l, IsCompact (K l))
    (hAngDim : 1 < Fintype.card I) (hDim : Fintype.card (PUnit.{1} ⊕ (I ⊕ J)) = Fintype.card M)
    (hΨ : ∀ l, ∀ q ∈ K l, ∀ᶠ p in 𝓝 ((0 : ℝ), q), ContDiffAt ℝ ∞ (Ψ l) p)
    (hg : ∀ l, ∀ q ∈ K l, ∀ᶠ y in 𝓝 (Ψ l (0, q)).1, ∀ i j, ContDiffAt ℝ ∞ (fun w => g l w i j) y)
    (hPD : ∀ l, ∀ q ∈ K l, ∀ᶠ y in 𝓝 (Ψ l (0, q)).1, (g l y).PosDef)
    (hSc : ∀ l, ∀ q ∈ K l, 0 < coordinateScalarCurvature (g l) (coordinateChristoffel (g l)) (Ψ l (0, q)).1)
    (hCollar : ∀ l, ∀ q ∈ K l, ∀ᶠ p in 𝓝 ((0 : ℝ), q),
      coordinateGeodesicCollarPullbackMetric (g l) (Ψ l) (collarCoordinatePoint p.1 p.2) =
        collarCoordinateMetric (coordinateGeodesicSlicePullbackMetric (g l) (Ψ l)) (collarCoordinatePoint p.1 p.2))
    (hAngular₀ : ∀ l, ∀ q ∈ K l, ∀ᶠ z in 𝓝 q, ∀ i, coordinateGeodesicAngularDifferential (Ψ l) i (0, z) = 0)
    (hMixed₀ : ∀ l, ∀ q ∈ K l, ∀ᶠ z in 𝓝 q, ∀ i j,
      fderiv ℝ (coordinateGeodesicAngularDifferential (Ψ l) i) (0, z) (1, 0) ⬝ᵥ
        (g l (Ψ l (0, z)).1 *ᵥ coordinateGeodesicTangentDifferential (Ψ l) j (0, z)) = 0)
    (hRound : ∀ l, ∀ q ∈ K l, ∀ᶠ z in 𝓝 q, ∀ i j,
      fderiv ℝ (coordinateGeodesicAngularDifferential (Ψ l) i) (0, z) (1, 0) ⬝ᵥ
        (g l (Ψ l (0, z)).1 *ᵥ fderiv ℝ (coordinateGeodesicAngularDifferential (Ψ l) j) (0, z) (1, 0)) =
        conformalCoordinateMetric roundStereographicScale (firstCoordinateProjection z) i j)
    (hBase : ∀ l, ∀ q ∈ K l, ∀ᶠ z in 𝓝 q, ∀ i j, coordinateGeodesicTangentDifferential (Ψ l) i (0, z) ⬝ᵥ
      (g l (Ψ l (0, z)).1 *ᵥ coordinateGeodesicTangentDifferential (Ψ l) j (0, z)) = b l (secondCoordinateProjection z) i j)
    (hbSymm : ∀ l y i j, b l y i j = b l y j i)
    (hbPD : ∀ l, ∀ q ∈ K l, (b l (secondCoordinateProjection q)).PosDef)
    (hbSmooth : ∀ l, ∀ q ∈ K l, ∀ i j, ContDiffAt ℝ ∞ (fun y => b l y i j) (secondCoordinateProjection q))
    {Rcap : ℝ} (hRcap : 0 < Rcap) :
    ∃ (S ρ T : ℝ) (r τ : ℝ → ℝ), 0 < ρ ∧ ρ < S ∧ 0 < T ∧ ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ τ ∧
      (∀ s ≤ ρ, r s = ρ) ∧ (∀ s ≥ S, r s = r S + (s - S)) ∧
      (∀ s < 2 * S, 0 < r s ∧ r s < Rcap) ∧
      (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ≤ 0, τ t = 0) ∧ (∀ t ≥ T, τ t = 1) ∧
      ∀ l, ∀ q ∈ K l,
        let a : V I → Matrix I I ℝ := conformalCoordinateMetric roundStereographicScale
        let P := productCoordinateMetric (fun x => ρ ^ 2 • a x) (b l);
        let H := coordinateSurgeryCollarMetric (coordinateGeodesicSlicePullbackMetric (g l) (Ψ l)) P ρ r τ;
        (∀ s < 2 * S, positiveSmoothCoordinateMetricAt H (collarCoordinatePoint s q)) ∧
        (∀ s ∈ Ioo S (2 * S), H =ᶠ[𝓝 (collarCoordinatePoint s q)]
          coordinateMetricPullback (coordinateGeodesicCollarPullbackMetric (g l) (Ψ l))
            (coordinateCollarRadialShift (r S - S))) ∧
        ∀ s < -T, H =ᶠ[𝓝 (collarCoordinatePoint s q)] collarCoordinateMetric (fun _ => P) := by
  let a : V I → Matrix I I ℝ := conformalCoordinateMetric roundStereographicScale
  let G (l : Λ) := coordinateGeodesicSlicePullbackMetric (g l) (Ψ l)
  have haSymm (x : V I) (i j : I) : a x i j = a x j i := by
    simp [a, conformalCoordinateMetric, Matrix.one_apply, eq_comm]
  have haDet (x : V I) : IsUnit (a x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.one.smul (roundStereographicScale_pos x)).isUnit
  have hbDet (l : Λ) (q : Slice I J) (hq : q ∈ K l) : IsUnit (b l (secondCoordinateProjection q)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hbPD l q hq).isUnit
  have hT (l : Λ) (q : Slice I J) (hq : q ∈ K l) :
      Tendsto (fun p : Param I J => (Ψ l p).1) (𝓝 (0, q)) (𝓝 (Ψ l (0, q)).1) :=
    (hΨ l q hq).self_of_nhds.continuousAt.fst
  have hSymm (l : Λ) (q : Slice I J) (hq : q ∈ K l) :
      ∀ᶠ p in 𝓝 ((0 : ℝ), q), ∀ i j, g l (Ψ l p).1 i j = g l (Ψ l p).1 j i :=
    ((hT l q hq).eventually (hPD l q hq)).mono fun p hp i j => by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hp.isHermitian.eq j) i
  choose A C B hA₀ hB₀ hASymm hBSymm hBlocks using fun l =>
    coordinateGeodesicSlicePullbackMetric_exists_compact_thinTubeBlocks (g l) (Ψ l) a (b l) haSymm (hbSymm l)
      (hΨ l) (fun q hq => (hT l q hq).eventually (hg l q hq)) (hSymm l)
      (hAngular₀ l) (hMixed₀ l) (hRound l) (hBase l)
  have hReg (l : Λ) (q : Slice I J) (hq : q ∈ K l) := (hBlocks l q hq).2.self_of_nhds
  choose δ hδ hUniform using fun l =>
    coordinateGeodesicCollar_compact_exists_positive_uniform_lower_bound (g l) (Ψ l) (A l) (C l) (B l)
      (hK l) hDim (hΨ l) (hg l) (hPD l) (hSc l) (fun q hq => (hBlocks l q hq).1) (hCollar l)
      (fun q hq i j => ((hReg l q hq).1 i j).of_le (by simp))
      (fun q hq i j => ((hReg l q hq).2.2 i j).of_le (by simp))
      (fun q hq i j => ((hReg l q hq).2.1 i j).of_le (by simp))
      (fun q _ => hA₀ l q ▸ haDet _) (fun q hq => hB₀ l q ▸ hbDet l q hq)
  have hδ₀ : ∃ d : ℝ, 0 < d ∧ ∀ l, d ≤ δ l := by
    by_cases h : (Set.range δ).Nonempty
    · obtain ⟨_, ⟨l, rfl⟩, hMin⟩ := (Set.finite_range δ).isCompact.exists_isMinOn h continuous_id.continuousOn
      exact ⟨δ l, hδ l, fun k => hMin (Set.mem_range_self k)⟩
    · exact ⟨1, zero_lt_one, fun l => (h ⟨δ l, Set.mem_range_self l⟩).elim⟩
  obtain ⟨d, hd, hδd⟩ := hδ₀
  let β : ℝ := (Fintype.card I : ℝ) * (Fintype.card I - 1) / 2
  have hRoundPos : 0 < (Fintype.card I : ℝ) * (Fintype.card I - 1) := by
    rw [← roundStereographicScalarCurvature (0 : V I)]
    exact roundStereographicScalarCurvature_pos _ hAngDim
  have hβ : 0 < β := half_pos hRoundPos
  have hβa (x : V I) : β < coordinateScalarCurvature a (coordinateChristoffel a) x := by
    rw [show coordinateScalarCurvature a (coordinateChristoffel a) x = _ from roundStereographicScalarCurvature x]
    exact half_lt_self hRoundPos
  have hNearBy (l : Λ) : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ K l,
      ContDiffAt ℝ ∞ (Ψ l) (r, q) ∧
      (∀ i j, ContDiffAt ℝ ∞ (fun y => g l y i j) (Ψ l (r, q)).1) ∧ (g l (Ψ l (r, q)).1).PosDef ∧
      (fun p : Param I J => G l p.1 p.2) =ᶠ[𝓝 (r, q)] fun p => thinTubeSliceMetric (A l) (C l) (B l) p.1 p.2 := by
    apply (hK l).eventually_forall_of_forall_eventually
    intro q hq
    exact (hΨ l q hq).and (((hT l q hq).eventually (hg l q hq)).and
      (((hT l q hq).eventually (hPD l q hq)).and ((hBlocks l q hq).1.eventuallyEq_nhds)))
  have hOverlap (l : Λ) : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ K l,
      (∀ᶠ p in 𝓝 (r, q), ∀ i j, g l (Ψ l p).1 i j = g l (Ψ l p).1 j i) ∧
      ∀ᶠ p in 𝓝 (r, q), coordinateGeodesicCollarPullbackMetric (g l) (Ψ l) (collarCoordinatePoint p.1 p.2) =
        collarCoordinateMetric (G l) (collarCoordinatePoint p.1 p.2) := by
    apply (hK l).eventually_forall_of_forall_eventually
    intro q hq
    exact (eventually_eventually_nhds.mpr (hSymm l q hq)).and
      (eventually_eventually_nhds.mpr (hCollar l q hq))
  obtain ⟨ε, hε, hNear⟩ := Metric.eventually_nhds_iff.mp
    (Filter.eventually_all.mpr fun l => (hNearBy l).and ((hUniform l).and (hOverlap l)))
  obtain ⟨S, ρ, T, r, τ, hρ, hS, hT₁, hr, hτ, hInner, hOuter, hRadius, hRange, hτInner, hτOuter, hBend, hStraight⟩ :=
    thinTubeSurgery_family_exists_common_profiles A C B (fun _ => a) b K hK hd hβ (lt_min hRcap hε)
      hA₀ hB₀ hASymm hBSymm (fun _ => haSymm) hbSymm
      (fun l q hq i j => ((hReg l q hq).1 i j).of_le (by simp))
      (fun l q hq i j => ((hReg l q hq).2.1 i j).of_le (by simp))
      (fun l q hq i j => ((hReg l q hq).2.2 i j).of_le (by simp))
      (fun _ q _ i j => roundStereographicMetric_contDiffAt i j (firstCoordinateProjection q))
      (fun l q hq i j => (hbSmooth l q hq i j).of_le (by simp))
      (fun _ q _ => haDet _) hbDet (fun _ q _ => hβa _)
      (fun l => (hUniform l).mono fun ρ h q hq hp => (hδd l).trans (h q hq hp.ne').2.le)
  have hDist (s : ℝ) (hs : s < 2 * S) : dist (r s) 0 < ε := by
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_pos (hRadius s hs).1] using
      (hRadius s hs).2.trans_le (min_le_right _ _)
  have hBendActual (l : Λ) (q : Slice I J) (hq : q ∈ K l) (s : ℝ) (hs : s < 2 * S) :
      positiveSmoothCoordinateMetricAt (collarCoordinateMetric (fun t => G l (r t))) (collarCoordinatePoint s q) := by
    obtain ⟨hΨs, hgs, hPDs, he⟩ := ((hNear (hDist s hs) l).1 q hq)
    have hPs := ((hNear (hDist s hs) l).2.1 q hq (hRadius s hs).1.ne').1
    let W := collarCoordinateComponents (I := I ⊕ J)
    let Z (z : PUnit.{1} ⊕ (I ⊕ J) → ℝ) := (r (W z).1, (W z).2)
    have hZ : Tendsto Z (𝓝 (collarCoordinatePoint s q)) (𝓝 (r s, q)) := by
      have hCont : Continuous Z :=
        (hr.continuous.comp (continuous_fst.comp W.continuous)).prodMk (continuous_snd.comp W.continuous)
      have hVal : Z (collarCoordinatePoint s q) = (r s, q) := rfl
      rw [← hVal]
      exact hCont.continuousAt
    have hEq : collarCoordinateMetric (fun t => G l (r t)) =ᶠ[𝓝 (collarCoordinatePoint s q)]
        collarCoordinateMetric (fun t => thinTubeSliceMetric (A l) (C l) (B l) (r t)) :=
      (hZ.eventually he).mono fun z hz => by
        change fromBlocks _ _ _ (G l (Z z).1 (Z z).2) =
          fromBlocks _ _ _ (thinTubeSliceMetric (A l) (C l) (B l) (Z z).1 (Z z).2)
        exact congrArg (fromBlocks 1 0 0) hz
    apply coordinateGeodesicBentCollar_positiveSmoothAt (g l) (Ψ l) r s q hr.contDiffAt hΨs hgs hPDs
      ((Matrix.isUnit_iff_isUnit_det _).mp hPs.isUnit)
    let h := collarCoordinateMetric (fun t => G l (r t))
    change 0 < coordinateScalarCurvature h (coordinateChristoffel h) (collarCoordinatePoint s q)
    rw [coordinateScalarCurvature_metric_congr hEq]
    exact hBend l s hs q hq
  have hDistρ : dist ρ 0 < ε := by
    have hs : ρ < 2 * S := by linarith
    simpa only [hInner ρ le_rfl] using hDist ρ hs
  let P (l : Λ) := productCoordinateMetric (fun x => ρ ^ 2 • a x) (b l)
  have hStraightActual (l : Λ) (q : Slice I J) (hq : q ∈ K l) (s : ℝ) :
      positiveSmoothCoordinateMetricAt
        (collarCoordinateMetric (fun t z => (1 - τ t) • G l ρ z + τ t • P l z))
        (collarCoordinatePoint s q) := by
    obtain ⟨hΨρ, hgρ, _, hEq⟩ := (hNear hDistρ l).1 q hq
    have hGPD : (G l ρ q).PosDef := ((hNear hDistρ l).2.1 q hq hρ.ne').1
    let W := collarCoordinateComponents (I := I ⊕ J)
    let Z (z : PUnit.{1} ⊕ (I ⊕ J) → ℝ) := (ρ, (W z).2)
    have hZ : Tendsto Z (𝓝 (collarCoordinatePoint s q)) (𝓝 (ρ, q)) := by
      have hCont : Continuous Z := continuous_const.prodMk (continuous_snd.comp W.continuous)
      exact hCont.continuousAt
    have hPPD : (P l q).PosDef := fromBlocks_zero_posDef
      ((Matrix.PosDef.one.smul (roundStereographicScale_pos (firstCoordinateProjection q))).smul (sq_pos_of_pos hρ))
      (hbPD l q hq)
    have hGSmooth (i j : I ⊕ J) : ContDiffAt ℝ ∞ (fun z => G l ρ z i j) q :=
      (coordinateGeodesicSlicePullbackMetric_contDiffAt (g l) (Ψ l) (ρ, q) hΨρ hgρ i j).comp q
        (contDiffAt_const.prodMk contDiffAt_id)
    have hPSmooth (i j : I ⊕ J) : ContDiffAt ℝ ∞ (fun z => P l z i j) q := by
      rcases i with i | i <;> rcases j with j | j
      · exact contDiffAt_const.mul ((roundStereographicMetric_smoothAt (firstCoordinateProjection q) i j).comp q
          (firstCoordinateProjection (I := I) (J := J)).contDiff.contDiffAt)
      · exact contDiffAt_const
      · exact contDiffAt_const
      · exact (hbSmooth l q hq i j).comp q (secondCoordinateProjection (I := I) (J := J)).contDiff.contDiffAt
    let h := collarCoordinateMetric (fun t z => (1 - τ t) • G l ρ z + τ t • P l z)
    let h' := collarCoordinateMetric (fun t => thinTubeStraightenedSliceMetric (A l) (C l) (B l) a (b l) (τ t) ρ)
    have hBlend : h =ᶠ[𝓝 (collarCoordinatePoint s q)] h' := by
      filter_upwards [hZ.eventually hEq] with z hz
      change G l ρ (W z).2 = thinTubeSliceMetric (A l) (C l) (B l) ρ (W z).2 at hz
      simp only [h, h', P, collarCoordinateMetric, thinTubeStraightenedSliceMetric_eq_blend]
      rw [show G l ρ (collarCoordinateComponents z).2 = _ from hz]
    apply collarCoordinateMetric_blend_positiveSmoothAt (G l ρ) (P l) τ s q hGPD hPPD hGSmooth hPSmooth
      hτ.contDiffAt (hRange s)
    change 0 < coordinateScalarCurvature h (coordinateChristoffel h) (collarCoordinatePoint s q)
    rw [coordinateScalarCurvature_metric_congr hBlend]
    exact hStraight l s q hq
  refine ⟨S, ρ, T, r, τ, hρ, hS, hT₁, hr, hτ, hInner, hOuter,
    fun s hs => ⟨(hRadius s hs).1, (hRadius s hs).2.trans_le (min_le_left _ _)⟩, hRange, hτInner, hτOuter, ?_⟩
  intro l q hq
  apply coordinateSurgeryCollarMetric_positiveSmooth (G l) (P l) q
    (coordinateGeodesicCollarPullbackMetric (g l) (Ψ l)) S ρ T r τ hρ hS hT₁ hInner hτInner hτOuter
    _ _ (hBendActual l q hq) _ (hStraightActual l q hq)
  · have hIncl : Tendsto (fun z : Slice I J => (ρ, z)) (𝓝 q) (𝓝 (ρ, q)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hIncl.eventually ((hNear hDistρ l).2.2 q hq).1] with z hz i j
    exact coordinateMetricPair_symm (g l (Ψ l (ρ, z)).1) hz _ _
  · exact Eventually.of_forall fun z i j => by
      rcases i with i | i <;> rcases j with j | j
      · exact congrArg (fun y : ℝ => ρ ^ 2 * y) (haSymm _ i j)
      · rfl
      · rfl
      · exact hbSymm l _ i j
  · intro s hs
    have hR (t : ℝ) (ht : S ≤ t) : r t = t + (r S - S) := by rw [hOuter t ht]; ring
    apply coordinateBentCollar_eventuallyEq_radialShift _ _ r s _ q
      ((isOpen_Ioi.eventually_mem hs.1).mono fun t ht => hR t ht.le)
    rw [← hR s hs.1.le]
    exact ((hNear (hDist s hs.2) l).2.2 q hq).2

end

end Uniruledness.AbelianCover
