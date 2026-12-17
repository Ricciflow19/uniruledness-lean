import Uniruledness.AbelianCover.NormalizationInertiaProductCoordinates
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentChartCoordinates

/-!
# Product neighborhoods through actual cubic branch points
-/

namespace Uniruledness.AbelianCover

open Filter Metric Set TopologicalSpace
open scoped Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev H := Fin 2 → ℂ
private abbrev W := H × ℂ

set_option maxHeartbeats 6900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The chart coordinate of a vanishing active radical is zero. -/
theorem NormalizationComplexAnalyticChart.branch_coordinate_zero
    (A : NormalizationComplexAnalyticChart) (B : Finset (Fin 3))
    (hScale : MixedCubicEncodeEquivariant B A.encode)
    {q : Z} (hq : q ∈ A.chart.source) {j : Fin 3} (hj : j ∈ B)
    (hRoot : (A.decode (A.chart q)).2 j = 0) :
    A.chart q j = 0 := by
  let v := A.chart q
  let u := A.decode v
  let m (k : Fin 3) : ℂ := if k = j then 0 else 1
  have hm : m * u.2 = u.2 := by
    funext k
    by_cases hk : k = j
    · subst k
      change m j * u.2 j = u.2 j
      rw [show u.2 j = 0 from hRoot, mul_zero]
    · change m k * u.2 k = u.2 k
      simp [m, hk]
  have h := hScale m u
  have hv := A.encode_decode v (A.chart.map_source hq)
  rw [hm, Prod.eta, hv] at h
  have he := congrFun h j
  simpa [mixedCubicCoordinateScale, m, hj] using he

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Around a point of an actual branch there is a product neighborhood
inside the section domain for which all its inertia rotations stay
in the same mixed cubic chart. -/
theorem NormalizationComplexAnalyticChart.exists_branch_product_domain
    (A : NormalizationComplexAnalyticChart) (B : Finset (Fin 3))
    (hScale : MixedCubicEncodeEquivariant B A.encode)
    {q : Z} {U : Opens Z} (hq : q ∈ A.chart.source) (hqU : q ∈ U)
    {j : Fin 3} (hj : j ∈ B) (hRoot : (A.decode (A.chart q)).2 j = 0) :
    ∃ (S : Set H) (R : ℝ), IsOpen S ∧ 0 < R ∧
      (rayZeroNormalProductEquiv j (A.chart q)).1 ∈ S ∧
      (rayZeroNormalProductEquiv j (A.chart q)).2 = 0 ∧
      MapsTo (rayZeroNormalProductEquiv j).symm (S ×ˢ closedBall 0 R)
        (holomorphicCotangentExtraChartDomain A.chart U) ∧
      ∀ p ∈ S ×ˢ closedBall 0 R, ∀ μ : rootsOfUnity 3 ℂ,
        normalizationComplexBranchMultiplier (A.radicalOrder j.castSucc) μ •
          A.chart.symm ((rayZeroNormalProductEquiv j).symm p) ∈ A.chart.source := by
  let v := A.chart q
  let e := rayZeroNormalProductEquiv j
  let D := holomorphicCotangentExtraChartDomain A.chart U
  have hv : v ∈ D := by
    refine ⟨A.chart.map_source hq, ?_⟩
    change A.chart.symm (A.chart q) ∈ U
    rwa [A.chart.left_inv hq]
  have hD : IsOpen D := A.chart.symm.continuousOn.isOpen_inter_preimage A.chart.open_target U.isOpen
  have hv0 : (e v).2 = 0 := A.branch_coordinate_zero B hScale hq hj hRoot
  have hAll : ∀ᶠ w in 𝓝 v, ∀ μ : rootsOfUnity 3 ℂ,
      normalizationComplexBranchMultiplier (A.radicalOrder j.castSucc) μ •
        A.chart.symm w ∈ A.chart.source := by
    apply eventually_all.mpr
    intro μ
    let g := normalizationComplexBranchMultiplier (A.radicalOrder j.castSucc) μ
    have hFix : g • q = q := A.branchInertia_fixes hq hRoot μ
    have hvS : g • A.chart.symm v ∈ A.chart.source := by
      change g • A.chart.symm (A.chart q) ∈ A.chart.source
      rw [A.chart.left_inv hq, hFix]
      exact hq
    have hCont : ContinuousAt (fun w => g • A.chart.symm w) v :=
      (continuous_const_smul g).continuousAt.comp (A.chart.symm.continuousAt hv.1)
    exact hCont.eventually (A.chart.open_source.eventually_mem hvS)
  obtain ⟨O, hO, hOpen, hvO⟩ := _root_.mem_nhds_iff.mp ((hD.eventually_mem hv).and hAll)
  have hev : e v ∈ e.symm ⁻¹' O := by simpa only [mem_preimage, e.symm_apply_apply] using hvO
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.mp (hOpen.preimage e.symm.continuous) (e v) hev
  let S := ball (e v).1 δ
  let R := δ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hIncl : MapsTo e.symm (S ×ˢ closedBall 0 R) O := by
    intro p hp
    apply hδO
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, hv0]
    have hlt : R < δ := by dsimp [R]; linarith
    exact ⟨mem_ball.mp hp.1, (mem_closedBall.mp hp.2).trans_lt hlt⟩
  exact ⟨S, R, isOpen_ball, hR, mem_ball_self hδ, hv0, fun _ hp => (hO (hIncl hp)).1,
    fun _ hp => (hO (hIncl hp)).2⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual normalization supplies the product neighborhoods at
every ramified coordinate of a suitable holomorphic chart. -/
theorem normalizationComplexPoint_has_branch_product_domains (q : Z) (U : Opens Z) (hqU : q ∈ U) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V) (A : NormalizationComplexAnalyticChart),
      q ∈ A.chart.source ∧ MixedCubicEncodeEquivariant B A.encode ∧
      (∀ᶠ v in 𝓝 (A.chart q), e (A.decode v).1 = mixedCubicBaseCoordinates B v) ∧
      ∀ j ∈ B, ∃ (S : Set H) (R : ℝ), IsOpen S ∧ 0 < R ∧
        (rayZeroNormalProductEquiv j (A.chart q)).1 ∈ S ∧
        (rayZeroNormalProductEquiv j (A.chart q)).2 = 0 ∧
        MapsTo (rayZeroNormalProductEquiv j).symm (S ×ˢ closedBall 0 R)
          (holomorphicCotangentExtraChartDomain A.chart U) ∧
        ∀ p ∈ S ×ˢ closedBall 0 R, ∀ μ : rootsOfUnity 3 ℂ,
          normalizationComplexBranchMultiplier (A.radicalOrder j.castSucc) μ •
            A.chart.symm ((rayZeroNormalProductEquiv j).symm p) ∈ A.chart.source := by
  obtain ⟨B, e, A, hq, _, _, _, _, hProj, hScale, hRoots⟩ :=
    normalizationComplexPoint_has_analyticChart_with_baseProjection_and_diagonalEncoding q
  exact ⟨B, e, A, hq, hScale, hProj,
    fun j hj => A.exists_branch_product_domain B hScale hq hqU hj ((hRoots j).mpr hj)⟩

end

end Uniruledness.AbelianCover
