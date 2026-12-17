import Uniruledness.AbelianCover.MixedCubicPolydiscDescent
import Uniruledness.AbelianCover.NormalizationBranchProductDomain

/-!
# A simultaneous polydisc for all the actual branch coordinates
-/

namespace Uniruledness.AbelianCover

open Filter Metric Set TopologicalSpace
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

/-- A uniform coordinate polydisc is the ball for the product norm. -/
theorem complexCoordinatePolydisc_const_radius (c : V) {r : ℝ} (hr : 0 < r) :
    complexCoordinatePolydisc c (fun _ => r) = ball c r := by
  ext x
  change (∀ j, x j ∈ ball (c j) r) ↔ x ∈ ball c r
  simp only [mem_ball_iff_norm, pi_norm_lt_iff hr, Pi.sub_apply]

/-- The matrix describing a single inertia rotation replaces exactly
the selected coordinate. -/
theorem cubicSingleCoordinateRotation_apply_update (j : Fin 3) (u : ℂ) (x : V) :
    cubicSingleCoordinateRotation j u x = Function.update x j (u * x j) := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [cubicSingleCoordinateRotation, mixedCubicCoordinateScale]
  · simp [cubicSingleCoordinateRotation, mixedCubicCoordinateScale, hk]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 3072 in
set_option backward.isDefEq.respectTransparency false in
/-- In a fixed mixed cubic chart, shrink to a polydisc on which the
projection and all the relevant inertia rotations have their chart formulas. -/
theorem NormalizationComplexAnalyticChart.exists_mixedCubicPolydisc
    (A : NormalizationComplexAnalyticChart) (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V)
    (hScale : MixedCubicEncodeEquivariant B A.encode) {q : Z} (hq : q ∈ A.chart.source)
    {U : Opens Z} (hqU : q ∈ U) (he : (A.decode (A.chart q)).1 ∈ e.source)
    (hProj : ∀ᶠ v in 𝓝 (A.chart q), e (A.decode v).1 = mixedCubicBaseCoordinates B v)
    (hRoots : ∀ j, (A.decode (A.chart q)).2 j = 0 ↔ j ∈ B) :
    ∃ r : ℝ, 0 < r ∧
      (∀ v ∈ complexCoordinatePolydisc (A.chart q) (fun _ => r),
        v ∈ A.chart.target ∧ A.chart.symm v ∈ U ∧
          (A.decode v).1 ∈ e.source ∧ e (A.decode v).1 = mixedCubicBaseCoordinates B v) ∧
      ∀ j ∈ B, ∀ (μ : rootsOfUnity 3 ℂ), ∀ v ∈ complexCoordinatePolydisc (A.chart q) (fun _ => r),
        let g := normalizationComplexBranchMultiplier (A.radicalOrder j.castSucc) μ
        g • A.chart.symm v ∈ A.chart.source ∧
          A.chart (g • A.chart.symm v) = Function.update v j (μ.val * v j) := by
  let c := A.chart q
  have hc := A.chart.map_source hq
  have hD : IsOpen (holomorphicCotangentExtraChartDomain A.chart U) :=
    A.chart.symm.continuousOn.isOpen_inter_preimage A.chart.open_target U.isOpen
  have hDU : c ∈ holomorphicCotangentExtraChartDomain A.chart U :=
    ⟨hc, show A.chart.symm (A.chart q) ∈ U from (A.chart.left_inv hq).symm ▸ hqU⟩
  have heD : ∀ᶠ v in 𝓝 c, (A.decode v).1 ∈ e.source := by
    have hDecode := (A.decode_analytic c hc).continuousAt
    exact (continuous_fst.continuousAt.comp hDecode).eventually (e.open_source.eventually_mem he)
  have hInertia : ∀ᶠ v in 𝓝 c, ∀ (j : B), ∀ (μ : rootsOfUnity 3 ℂ),
      normalizationComplexBranchMultiplier (A.radicalOrder j.val.castSucc) μ •
        A.chart.symm v ∈ A.chart.source := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro μ
    let g := normalizationComplexBranchMultiplier (A.radicalOrder j.val.castSucc) μ
    have hFix := A.branchInertia_fixes hq ((hRoots j.val).mpr j.property) μ
    have hSource : g • A.chart.symm c ∈ A.chart.source := by
      rw [show c = A.chart q from rfl, A.chart.left_inv hq, hFix]
      exact hq
    exact ((continuous_const_smul g).continuousAt.comp (A.chart.symm.continuousAt hc)).eventually
      (A.chart.open_source.eventually_mem hSource)
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp
    ((hD.eventually_mem hDU).and (heD.and (hProj.and hInertia)))
  refine ⟨r, hr, ?_, ?_⟩
  · intro v hv
    have h := hR ((complexCoordinatePolydisc_const_radius c hr).subset hv)
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2.1⟩
  · intro j hj μ v hv
    have h := hR ((complexCoordinatePolydisc_const_radius c hr).subset hv)
    have hgv := h.2.2.2 ⟨j, hj⟩ μ
    refine ⟨hgv, ?_⟩
    rw [A.deck_mixedCubicCoordinates B hScale _ h.1.1 hgv,
      normalizationBranchInertia_mixedCoordinateScale A.radicalOrder B hj μ,
      cubicSingleCoordinateRotation_apply_update]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 3072 in
set_option backward.isDefEq.respectTransparency false in
/-- A single polydisc around an actual normalization point works
for the mixed cubic projection and for all branch inertia actions. -/
theorem normalizationComplexPoint_has_mixedCubicPolydisc (q : Z) (U : Opens Z) (hqU : q ∈ U) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V) (A : NormalizationComplexAnalyticChart)
      (r : ℝ), q ∈ A.chart.source ∧ 0 < r ∧ MixedCubicEncodeEquivariant B A.encode ∧
      let c := A.chart q
      let p := (A.decode c).1
      (p ∈ e.source ∧ AnalyticAt ℂ e p ∧ AnalyticAt ℂ e.symm (e p)) ∧
      (∀ j ∈ B, c j = 0) ∧
      (∀ v ∈ complexCoordinatePolydisc c (fun _ => r),
        v ∈ A.chart.target ∧ A.chart.symm v ∈ U ∧
          (A.decode v).1 ∈ e.source ∧ e (A.decode v).1 = mixedCubicBaseCoordinates B v) ∧
      (∀ j ∈ B, ∀ (μ : rootsOfUnity 3 ℂ), ∀ v ∈ complexCoordinatePolydisc c (fun _ => r),
        let g := normalizationComplexBranchMultiplier (A.radicalOrder j.castSucc) μ
        g • A.chart.symm v ∈ A.chart.source ∧
          A.chart (g • A.chart.symm v) = Function.update v j (μ.val * v j)) := by
  obtain ⟨B, e, A, hq, he, _, _, _, hProj, hScale, hRoots⟩ :=
    normalizationComplexPoint_has_analyticChart_with_baseProjection_and_diagonalEncoding q
  obtain ⟨r, hr, hD, hI⟩ := A.exists_mixedCubicPolydisc B e hScale hq hqU he.1 hProj hRoots
  exact ⟨B, e, A, r, hq, hr, hScale, he,
    fun j hj => A.branch_coordinate_zero B hScale hq hj ((hRoots j).mpr hj), hD, hI⟩

end

end Uniruledness.AbelianCover
