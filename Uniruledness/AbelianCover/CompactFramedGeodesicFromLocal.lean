import Uniruledness.AbelianCover.CompactFramedGeodesicData
import Uniruledness.AbelianCover.LocalFramedGeodesicChart

/-! Choose one uniform geodesic time window for the compact sphere cover. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m n : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Slice (m n : ℕ) := Fin n ⊕ Fin m → ℝ

variable {I : Type u} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev NativeMetric :=
  ContMDiffRiemannianMetric 𝓘(ℝ, I → ℝ) ∞ (I → ℝ) (TangentSpace (M := M) 𝓘(ℝ, I → ℝ))

set_option maxHeartbeats 4600000 in
/-- Local geodesic charts that describe one native framed tube admit
a finite compact cover and one common open time interval. The induced
base metrics are smooth, positive and compatible on this cover. -/
theorem exists_compactFramedGeodesicData_of_local
    (G : NativeMetric (I := I) (M := M)) (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (hTube : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) 𝓘(ℝ, I → ℝ) ∞ tube tube.source)
    (hTi : ContMDiffOn 𝓘(ℝ, I → ℝ) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    {R : ℝ} (hR : 0 < R) (hSrc : tube.source = univ ×ˢ ball (0 : V) R)
    (hLocal : ∀ y : Sphere E × Sphere V, Nonempty (LocalFramedGeodesicChart (m := m) (n := n) G tube y)) :
    ∃ Y : Finset (Sphere E × Sphere V),
      Nonempty (CompactFramedGeodesicData (m := m) (n := n) G tube R {y // y ∈ Y}) := by
  classical
  let P (y : Sphere E × Sphere V) := Classical.choice (hLocal y)
  let C (y : Sphere E × Sphere V) := surgerySphereSliceChart (m := m) (n := n) y.1 y.2
  let g (y : Sphere E × Sphere V) := riemannianPreferredChartMatrix G (P y).ambientCenter
  let phase (y : Sphere E × Sphere V) := (P y).phase
  let base (y : Sphere E × Sphere V) := framedTubeBaseCoordinateMetric (m := m) G tube y.1 (P y).ambientCenter
  let X (y : Sphere E × Sphere V) (w : ℝ × Slice m n) :=
    tube (((C y).symm w.2).1, w.1 • (((C y).symm w.2).2 : V))
  let Good (y : Sphere E × Sphere V) := {w : ℝ × Slice m n |
    ContDiffAt ℝ ∞ (phase y) w ∧ X y w ∈ (chartAt (I → ℝ) (P y).ambientCenter).source ∧
      chartAt (I → ℝ) (P y).ambientCenter (X y w) = (phase y w).1 ∧
      coordinateGeodesicCollarPullbackMetric (g y) (phase y) (collarCoordinatePoint w.1 w.2) =
        collarCoordinateMetric (coordinateGeodesicSlicePullbackMetric (g y) (phase y)) (collarCoordinatePoint w.1 w.2)}
  let Limit (y : Sphere E × Sphere V) := {z : Slice m n |
    (∀ i, coordinateGeodesicAngularDifferential (phase y) i (0, z) = 0) ∧
    (∀ i j, fderiv ℝ (coordinateGeodesicAngularDifferential (phase y) i) (0, z) (1, 0) ⬝ᵥ
      (g y (phase y (0, z)).1 *ᵥ coordinateGeodesicTangentDifferential (phase y) j (0, z)) = 0) ∧
    (∀ i j, fderiv ℝ (coordinateGeodesicAngularDifferential (phase y) i) (0, z) (1, 0) ⬝ᵥ
      (g y (phase y (0, z)).1 *ᵥ fderiv ℝ (coordinateGeodesicAngularDifferential (phase y) j) (0, z) (1, 0)) =
        conformalCoordinateMetric roundStereographicScale (firstCoordinateProjection z) i j) ∧
    ∀ i j, coordinateGeodesicTangentDifferential (phase y) i (0, z) ⬝ᵥ
      (g y (phase y (0, z)).1 *ᵥ coordinateGeodesicTangentDifferential (phase y) j (0, z)) =
      base y (secondCoordinateProjection z) i j}
  have hGood (y : Sphere E × Sphere V) : Good y ∈ 𝓝 ((0 : ℝ), C y y) :=
    ((P y).position.and (P y).gauss).mono fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  have hLim (y : Sphere E × Sphere V) : Limit y ∈ 𝓝 (C y y) :=
    (P y).angular_zero.and ((P y).mixed_zero.and ((P y).angular_round.and (P y).base_limit))
  have hTubeZero (p : Sphere E) : (p, (0 : V)) ∈ tube.source := by
    rw [hSrc]
    exact ⟨mem_univ _, mem_ball_self hR⟩
  have hBoxes (y : Sphere E × Sphere V) : ∃ ε > 0, ∃ O : Set (Slice m n),
      IsOpen O ∧ C y y ∈ O ∧ O ⊆ Limit y ∧ Ioo (-ε) ε ×ˢ O ⊆ Good y := by
    obtain ⟨T, O, hTO, h0T, hOO, hyO, hBox⟩ := mem_nhds_prod_iff'.mp (hGood y)
    obtain ⟨U, hU, hOU, hyU⟩ := _root_.mem_nhds_iff.mp (hLim y)
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hTO.mem_nhds h0T)
    have hI : Ioo (-ε) ε = ball (0 : ℝ) ε := by simp [Real.ball_eq_Ioo]
    refine ⟨ε, hε, O ∩ U, hOO.inter hOU, ⟨hyO, hyU⟩, inter_subset_right.trans hU, ?_⟩
    rw [hI]
    exact (prod_mono hBall inter_subset_left).trans hBox
  choose ε hε O hO hOC hOL hOG using hBoxes
  obtain ⟨Y, r, _, hrSub, hCompact, hCover⟩ := exists_finite_compact_surgery_sphere_charts O
    (fun y => (hO y).mem_nhds (hOC y))
  let Λ := {y // y ∈ Y}
  let K (i : Λ) := closedBall (C i.1 i.1) (r i.1)
  have hK (i : Λ) : K i ⊆ (C i.1).target ∩ O i.1 := hrSub i.1 i.2
  have hε₀ : ∃ t > 0, ∀ i : Λ, t ≤ ε i.1 := by
    by_cases h : (range fun i : Λ => ε i.1).Nonempty
    · obtain ⟨_, ⟨i, rfl⟩, hMin⟩ := (finite_range fun i : Λ => ε i.1).isCompact.exists_isMinOn h continuous_id.continuousOn
      exact ⟨ε i.1, hε i.1, fun j => hMin (mem_range_self j)⟩
    · exact ⟨1, zero_lt_one, fun i => (h ⟨ε i.1, mem_range_self i⟩).elim⟩
  obtain ⟨t₁, ht₁, hSmall⟩ := hε₀
  let t := min R t₁
  have ht : 0 < t := lt_min hR ht₁
  have hBox (i : Λ) (z : Slice m n) (hz : z ∈ K i) (v : ℝ) (hv : v ∈ Ioo (-t) t) :
      (v, z) ∈ Ioo (-ε i.1) (ε i.1) ×ˢ O i.1 := by
    have hte := (min_le_right R t₁).trans (hSmall i)
    exact ⟨⟨(neg_le_neg hte).trans_lt hv.1, hv.2.trans_le hte⟩, (hK i hz).2⟩
  have hGoodAt (i : Λ) (z : Slice m n) (hz : z ∈ K i) (v : ℝ) (hv : v ∈ Ioo (-t) t) :
      ∀ᶠ w in 𝓝 (v, z), w ∈ Good i.1 :=
    mem_of_superset ((isOpen_Ioo.prod (hO i.1)).mem_nhds (hBox i z hz v hv)) (hOG i.1)
  have hGood0 (i : Λ) (z : Slice m n) (hz : z ∈ K i) : (0, z) ∈ Good i.1 :=
    (hGoodAt i z hz 0 ⟨by linarith, ht⟩).self_of_nhds
  have hLimAt (i : Λ) (z : Slice m n) (hz : z ∈ K i) : ∀ᶠ w in 𝓝 z, w ∈ Limit i.1 :=
    mem_of_superset ((hO i.1).mem_nhds (hK i hz).2) (hOL i.1)
  refine ⟨Y, ⟨{
    radius := t
    radius_pos := ht
    radius_le := min_le_left _ _
    basePole := fun i => i.1.1
    normalPole := fun i => i.1.2
    ambientCenter := fun i => (P i.1).ambientCenter
    core := K
    phase := fun i => phase i.1
    baseMetric := fun i => base i.1
    compact := fun i => hCompact i.1 i.2
    cover := ?_
    core_in_chart := fun i _ hz => (hK i hz).1
    position := ?_
    smooth_germ := fun i z hz => (hGoodAt i z hz 0 ⟨by linarith, ht⟩).mono fun _ hw => hw.1
    gauss := fun i z hz => (hGoodAt i z hz 0 ⟨by linarith, ht⟩).mono fun _ hw => hw.2.2.2
    angular_zero := fun i z hz => (hLimAt i z hz).mono fun _ hw => hw.1
    mixed_zero := fun i z hz => (hLimAt i z hz).mono fun _ hw => hw.2.1
    angular_round := fun i z hz => (hLimAt i z hz).mono fun _ hw => hw.2.2.1
    base_limit := fun i z hz => (hLimAt i z hz).mono fun _ hw => hw.2.2.2
    base_symm := fun i z a b => framedTubeBaseCoordinateMetric_symm G tube i.1.1 (P i.1).ambientCenter z a b
    base_pos := ?_
    base_smooth := ?_
    base_change := ?_ }⟩⟩
  · intro x
    obtain ⟨y, hy, hx, hw⟩ := hCover x
    exact ⟨⟨y, hy⟩, hx, mem_interior_iff_mem_nhds.mpr (mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall)⟩
  · intro i z hz v hv C'
    have h := hGoodAt i z hz v hv
    exact ⟨h.self_of_nhds.1, h.self_of_nhds.2.1, h.mono fun _ hw => hw.2.2.1⟩
  · intro i z hz
    let B := surgeryCylinderSphereChart (k := m) i.1.1
    have hzB := ((surgerySphereSliceChart_target i.1.1 i.1.2 z).mp (hK i hz).1).1
    have ha := (hGood0 i z hz).2.1
    change tube (((C i.1).symm z).1, (0 : ℝ) • (((C i.1).symm z).2 : V)) ∈ _ at ha
    rw [zero_smul, surgerySphereSliceChart_symm_apply] at ha
    exact framedTubeBaseCoordinateMetric_posDef G tube i.1.1 (P i.1).ambientCenter (secondCoordinateProjection z) ha
      (framedTubeBaseCoordinateMap_fderiv_injective tube hTube hTi i.1.1 (P i.1).ambientCenter _ hzB (hTubeZero _) ha)
  · intro i z hz a b
    let B := surgeryCylinderSphereChart (k := m) i.1.1
    have hzB := ((surgerySphereSliceChart_target i.1.1 i.1.2 z).mp (hK i hz).1).1
    have ha := (hGood0 i z hz).2.1
    change tube (((C i.1).symm z).1, (0 : ℝ) • (((C i.1).symm z).2 : V)) ∈ _ at ha
    rw [zero_smul, surgerySphereSliceChart_symm_apply] at ha
    exact framedTubeBaseCoordinateMetric_contDiffAt G tube hTube i.1.1 (P i.1).ambientCenter _ hzB (hTubeZero _) ha a b
  · intro i j y Ci Cj hi hj hiK hjK
    have hiB := ((surgerySphereSliceChart_source i.1.1 i.1.2 y).mp hi).1
    have hjB := ((surgerySphereSliceChart_source j.1.1 j.1.2 y).mp hj).1
    have ha := (hGood0 i (Ci y) hiK).2.1
    have ha' := (hGood0 j (Cj y) hjK).2.1
    change tube ((Ci.symm (Ci y)).1, (0 : ℝ) • ((Ci.symm (Ci y)).2 : V)) ∈ _ at ha
    change tube ((Cj.symm (Cj y)).1, (0 : ℝ) • ((Cj.symm (Cj y)).2 : V)) ∈ _ at ha'
    rw [Ci.left_inv hi, zero_smul] at ha
    rw [Cj.left_inv hj, zero_smul] at ha'
    exact framedTubeBaseCoordinateMetric_chartChange G tube hTube i.1.1 j.1.1 (P i.1).ambientCenter
      (P j.1).ambientCenter y.1 hiB hjB (hTubeZero _) ha ha'

end

end Uniruledness.AbelianCover
