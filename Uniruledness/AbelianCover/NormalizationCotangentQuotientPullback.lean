import Uniruledness.AbelianCover.NormalizationCotangentUnramifiedQuotient
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentDeckLaws

/-!
# Pulling the unramified cotangent quotient back to arbitrary local charts
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Filter Opposite Set TopologicalSpace Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat
private abbrev Ω := V →L[ℂ] ℂ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Cotangent sections satisfy the usual change of covector coordinates
between any two of the analytic normalization charts. -/
theorem normalizationAnalyticCotangentChartCoordinates_change
    (A B : NormalizationComplexAnalyticChart) (U : Opens Z) (ω : holomorphicCotangentSections c U)
    (x : V) (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart U)
    (hB : A.chart.symm x ∈ B.chart.source) :
    let S := A.chart.symm.trans B.chart
    normalizationAnalyticCotangentChartCoordinates A U ω x =
      (normalizationAnalyticCotangentChartCoordinates B U ω (S x)).comp (fderiv ℂ S x) := by
  let hU : MapsTo (fun p : Z => (1 : NormalizationComplexDeckGroup) • p) (U : Set Z) U :=
    fun p hp => by simpa only [one_smul] using hp
  have h := normalizationAnalyticCotangentDeckPullback_apply_auxiliaryCharts A B 1 U hU ω x hx
    (by simpa only [one_smul] using hB)
  change normalizationAnalyticCotangentChartCoordinates A U ω x =
    (normalizationAnalyticCotangentChartCoordinates B U ω (B.chart (A.chart.symm x))).comp
      (fderiv ℂ (fun y => B.chart (A.chart.symm y)) x)
  simpa only [one_smul, normalizationAnalyticCotangentDeckPullback_one] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projection derivative onto a vertex is surjective at a point
with an unramified projection chart. -/
theorem normalizationProjectionInVertex_fderiv_surjective_of_projectionChart
    (i : MaximalChart) (A B : NormalizationComplexAnalyticChart)
    (hB : ∀ q ∈ B.chart.source, normalizationProjectionInVertex i q = B.chart q)
    (x : V) (hx : x ∈ A.chart.target) (h : A.chart.symm x ∈ B.chart.source) :
    Function.Surjective (fderiv ℂ (normalizationProjectionInVertex i ∘ A.chart.symm) x) := by
  let P := normalizationProjectionInVertex i ∘ A.chart.symm
  let T := A.chart.symm.trans B.chart
  let S := B.chart.symm.trans A.chart
  have hT : x ∈ T.source := ⟨hx, h⟩
  have hEq : P =ᶠ[𝓝 x] T := by
    filter_upwards [T.open_source.eventually_mem hT] with y hy
    exact hB _ hy.2
  have hS : T x ∈ S.source := by
    refine ⟨B.chart.map_source h, ?_⟩
    change B.chart.symm (B.chart (A.chart.symm x)) ∈ A.chart.source
    rw [B.chart.left_inv h]
    exact A.chart.map_target hx
  have hTS : (T : V → V) ∘ S =ᶠ[𝓝 (T x)] id := by
    filter_upwards [S.open_source.eventually_mem hS] with y hy
    change B.chart (A.chart.symm (A.chart (B.chart.symm y))) = y
    have hyA : B.chart.symm y ∈ A.chart.source := hy.2
    rw [A.chart.left_inv hyA, B.chart.right_inv hy.1]
  have hST : S (T x) = x := by
    change A.chart (B.chart.symm (B.chart (A.chart.symm x))) = x
    rw [B.chart.left_inv h, A.chart.right_inv hx]
  have hDT : DifferentiableAt ℂ (T : V → V) x := (A.transition_analyticAt B x hx h).differentiableAt
  have hDS : DifferentiableAt ℂ (S : V → V) (T x) :=
    (B.transition_analyticAt A (T x) hS.1 hS.2).differentiableAt
  have hRight : (fderiv ℂ T x).comp (fderiv ℂ S (T x)) = ContinuousLinearMap.id ℂ V := by
    rw [← hST] at hDT
    have he := fderiv_comp (T x) hDT hDS
    rw [hST, hTS.fderiv_eq, fderiv_id] at he
    exact he.symm
  rw [show fderiv ℂ (normalizationProjectionInVertex i ∘ A.chart.symm) x = fderiv ℂ T x from hEq.fderiv_eq]
  intro v
  exact ⟨fderiv ℂ S (T x) v, congrArg (fun L : V →L[ℂ] V => L v) hRight⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The sheet-independent quotient pulls back to the original holomorphic
form in any analytic chart over the unramified locus. -/
theorem normalizationAnalyticCotangentUnramifiedQuotient_pullback
    (i : MaximalChart) (a : CoverCharacter) (U : Opens Y) (ω : holomorphicCotangentSections c (f.frameHom U))
    (η : V → Ω)
    (hη : ∀ (B : NormalizationComplexAnalyticChart),
      (∀ q ∈ B.chart.source, normalizationProjectionInVertex i q = B.chart q) →
      ∀ (z : V), toricComplexVertexMap i z ∈ (U : Set Y) ∩ toricComplexBranchComplement →
      z ∈ B.chart.target →
      ∀ hP : normalizationComplexProjection (B.chart.symm z) = toricComplexVertexMap i z,
      η z = (normalizationVertexCharacterFrameValue i z (B.chart.symm z) hP a)⁻¹ •
          normalizationAnalyticCotangentChartCoordinates B (f.frameHom U) ω z)
    (A : NormalizationComplexAnalyticChart) (x z : V)
    (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart (f.frameHom U))
    (hz : toricComplexVertexMap i z ∈ (U : Set Y) ∩ toricComplexBranchComplement)
    (hP : normalizationComplexProjection (A.chart.symm x) = toricComplexVertexMap i z) :
    let P := normalizationProjectionInVertex i ∘ A.chart.symm
    Function.Surjective (fderiv ℂ P x) ∧
    normalizationAnalyticCotangentChartCoordinates A (f.frameHom U) ω x =
      normalizationVertexCharacterFrameValue i z (A.chart.symm x) hP a •
        (η z).comp (fderiv ℂ P x) := by
  let P := normalizationProjectionInVertex i ∘ A.chart.symm
  let q := A.chart.symm x
  have hUnram : normalizationComplexProjection q ∈ toricComplexBranchComplement := hP.symm ▸ hz.2
  obtain ⟨B, hB, _, hCoord⟩ := normalizationProjectionInVertex_exists_analyticChart i q hUnram z hP
  have hZ : B.chart q = z := by
    rw [← hCoord q hB, normalizationProjectionInVertex, hP, toricComplexVertexChart_apply_vertexMap]
  have hzB : z ∈ B.chart.target := hZ ▸ B.chart.map_source hB
  have hQ : B.chart.symm z = q := hZ ▸ B.chart.left_inv hB
  have hP' : normalizationComplexProjection (B.chart.symm z) = toricComplexVertexMap i z :=
    (congrArg normalizationComplexProjection hQ).trans hP
  have he := hη B hCoord z hz hzB hP'
  let u := normalizationVertexCharacterFrameValue i z q hP a
  have hU : normalizationVertexCharacterFrameValue i z (B.chart.symm z) hP' a = u := by
    have hCongr {p q : Z} (h : p = q)
        (hp : normalizationComplexProjection p = toricComplexVertexMap i z)
        (hq : normalizationComplexProjection q = toricComplexVertexMap i z) :
        normalizationVertexCharacterFrameValue i z p hp a =
          normalizationVertexCharacterFrameValue i z q hq a := by
      subst q
      rfl
    exact hCongr hQ hP' hP
  have hu : u ≠ 0 := normalizationVertexCharacterFrameValue_ne_zero i z q hP hz.2 a
  have hΩ : normalizationAnalyticCotangentChartCoordinates B (f.frameHom U) ω z = u • η z := by
    rw [hU] at he
    rw [he, smul_smul, mul_inv_cancel₀ hu, one_smul]
  let T := A.chart.symm.trans B.chart
  have hT : x ∈ T.source := ⟨hx.1, hB⟩
  have hNear : P =ᶠ[𝓝 x] T := by
    filter_upwards [T.open_source.eventually_mem hT] with y hy
    exact hCoord _ hy.2
  refine ⟨normalizationProjectionInVertex_fderiv_surjective_of_projectionChart i A B hCoord x hx.1 hB, ?_⟩
  have hChange := normalizationAnalyticCotangentChartCoordinates_change A B (f.frameHom U) ω x hx hB
  change normalizationAnalyticCotangentChartCoordinates A (f.frameHom U) ω x =
    (normalizationAnalyticCotangentChartCoordinates B (f.frameHom U) ω (T x)).comp (fderiv ℂ T x) at hChange
  change _ = u • (η z).comp (fderiv ℂ P x)
  rw [hChange, hNear.fderiv_eq, show T x = z from hZ, hΩ]
  rfl

end

end Uniruledness.AbelianCover
