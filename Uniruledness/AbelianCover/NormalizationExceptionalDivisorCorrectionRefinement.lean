import Uniruledness.AbelianCover.NormalizationExceptionalDivisorProduct
import Uniruledness.AbelianCover.NormalizationCanonicalCorrectionAtlas
import Uniruledness.AbelianCover.NormalizationRayZeroProjectionCharts

/-!
# Exceptional divisor frames subordinate to the toric correction atlas
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Uniruledness.AppendixA

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev M := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev C := normalizationCanonicalCorrectionChart

/-- The correction chart with its restricted analytic structure. -/
def NormalizationCanonicalCorrectionChart.toAnalyticChart {q : M}
    (D : NormalizationCanonicalCorrectionChart q) : NormalizationComplexAnalyticChart :=
  { D.ambient with
    chart := D.chart
    decode_analytic := fun v hv => D.ambient.decode_analytic v (D.domain_subset (D.target_subset_domain hv))
    encode_analytic := fun v hv => D.ambient.encode_analytic v (D.domain_subset (D.target_subset_domain hv))
    encode_decode := fun v hv => D.ambient.encode_decode v (D.domain_subset (D.target_subset_domain hv))
    base_coordinate := fun v hv => D.ambient.base_coordinate v (D.domain_subset (D.target_subset_domain hv))
    radical_coordinate := fun v hv => D.ambient.radical_coordinate v (D.domain_subset (D.target_subset_domain hv)) }

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem support_mem_correctionVertex (q : M) :
    normalizationComplexPointSupport q ∈ p ⁻¹ᵁ toricCechChartOpen ℂ (C q).ambient.baseIndex := by
  let D := C q
  let i := D.ambient.baseIndex
  let z := normalizationChartVertexProjection D.ambient (D.ambient.chart q)
  have hq : normalizationComplexProjection q = toricComplexVertexMap i z := by
    rw [normalizationChartVertexProjection_vertexMap D.ambient _ (D.ambient.chart.map_source D.center),
      D.ambient.chart.left_inv D.center]
  letI : IsOpenImmersion (maximalChartInclusion ℂ i) := maximalChartInclusion_isOpenImmersion ℂ i
  change p (normalizationComplexPointSupport q) ∈ (maximalChartInclusion ℂ i).opensRange
  rw [normalizationComplexPointSupport_projection_in_vertex q i z hq, hBranchPolynomialChart]
  exact ⟨(complexAffinePoint z ≫ Spec.map (CommRingCat.ofHom (maximalChartRingEquiv ℂ i).toRingHom))
    (IsLocalRing.closedPoint ℂ), rfl⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exceptional frames can be chosen on a finite refinement by
restrictions of the same correction charts used for toric curvature. -/
theorem normalizationExceptionalDivisorAtlas_exists_correctionRefinement :
    ∃ R : NormalizationExceptionalDivisorAtlas,
      ∀ i : R.indices, i.val ∈ (R.analyticChart i).chart.source ∧
        R.algebraicOpen i ≤ p ⁻¹ᵁ toricCechChartOpen ℂ (C i.val).ambient.baseIndex ∧
        R.analyticChart i = (C i.val).toAnalyticChart.restrictToAlgebraicOpen (R.algebraicOpen i) := by
  classical
  let R := Classical.choice normalizationExceptionalDivisorAtlas_nonempty
  let j (q : M) := (R.cover q).choose
  let U (q : M) := R.algebraicOpen (j q) ⊓ p ⁻¹ᵁ toricCechChartOpen ℂ (C q).ambient.baseIndex
  let A (q : M) := (C q).toAnalyticChart.restrictToAlgebraicOpen (U q)
  letI : IsFinite p := toricKummerCoverMap_isFinite ℂ (hBranchRatio ℂ)
  letI : IsSeparated (toricStructureMap ℂ) := toricStructureMap_separated ℂ
  letI : IsSeparated (p ≫ toricStructureMap ℂ) := inferInstance
  have hU (q : M) : IsAffineOpen (U q) := by
    let i := (C q).ambient.baseIndex
    letI : IsOpenImmersion (maximalChartInclusion ℂ i) := maximalChartInclusion_isOpenImmersion ℂ i
    letI : IsAffine (faceScheme ℂ (chartFacets i)) := inferInstanceAs (IsAffine (Spec _))
    have hV : IsAffineOpen (toricCechChartOpen ℂ i) := isAffineOpen_opensRange (maximalChartInclusion ℂ i)
    exact (isAffineHom_diagonal_iff (f := p ≫ toricStructureMap ℂ)).mp inferInstance
      ⊤ (isAffineOpen_top _) _ (by simp) _ (by simp) (R.isAffineOpen (j q)) (hV.preimage p)
  have hA (q : M) : q ∈ (A q).chart.source := by
    refine ⟨?_, R.subordinate (j q) q (R.cover q).choose_spec, support_mem_correctionVertex q⟩
    letI := normalizationCanonicalCorrectionChartedSpace
    exact mem_chart_source V q
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun q : M => (A q).chart.source)
    (fun q => (A q).chart.open_source) (fun q _ => mem_iUnion_of_mem q (hA q))
  have hSh (q : M) : ∃ i : S, q ∈ (A i.val).chart.source := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hS (mem_univ q))
    obtain ⟨hiS, hiq⟩ := mem_iUnion.mp hi
    exact ⟨⟨i, hiS⟩, hiq⟩
  obtain ⟨w, hw, hSum, hSupp, hSmooth⟩ := normalizationComplexAnalyticChart_exists_smoothPartition (fun i : S => A i.val) hSh
  let T : NormalizationExceptionalDivisorAtlas :=
    ⟨R.sheet, R.closed, R.overBoundary, R.productIdeal, R.disjointSupport, S, (fun i => A i.val),
      (fun i => U i.val), isAffineOpen_finsetInf_of_separated (p ≫ toricStructureMap ℂ) _ (fun i => hU i.val),
      hSh, (fun _ _ h => h.2), (fun a i => SchemeLineFrame.restrict _ (R.frame a (j i.val)) inf_le_left), w, hw, hSum, hSupp, hSmooth⟩
  exact ⟨T, fun i => ⟨hA i.val, inf_le_right, rfl⟩⟩

end

end Uniruledness.AbelianCover
