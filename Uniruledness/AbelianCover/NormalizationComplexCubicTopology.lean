import Mathlib.Topology.Constructions.SumProd
import Uniruledness.AbelianCover.ExplicitBranchComplexSolutionOpenCharts
import Uniruledness.AbelianCover.NormalizationComplexCubicPointCharts

/-!
# Transverse cubic charts in the ordinary topology of the normalized cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Topology Uniruledness.AppendixA

noncomputable section

private abbrev I := ToricHomogeneousIndex
private abbrev V := Fin 3 → ℂ
private abbrev p := toricProjectiveEmbedding ℂ

local instance cubicTopologyBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance cubicTopologyBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A polynomial cubic model embeds openly into the normalized complex
point space, over exactly the corresponding open set in the toric base. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_normalizationChart
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i)
    (a : V → toricComplexPoints) (hOpen : IsOpenEmbedding a)
    (ha : ∀ z, (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) ≫ p =
      complexProjectiveSchemePoint I (a z).val) :
    ∃ E : C.complexPolynomialSolutions → normalizationComplexPoints,
      IsOpenEmbedding E ∧ (∀ q, normalizationComplexProjection (E q) = a q.val.1) ∧
      range E = normalizationComplexProjection ⁻¹' (a '' C.complexBaseDomain) := by
  let b := branchComplexProjectiveChart C.perm
  let E (q : C.complexPolynomialSolutions) : normalizationComplexPoints :=
    ⟨((a q.val.1).val, b q.val.2), C.complexPolynomialSolution_projectivePair_mem a ha q⟩
  have hComm (q : C.complexPolynomialSolutions) : normalizationComplexProjection (E q) = a q.val.1 :=
    Subtype.ext rfl
  have hB := branchComplexProjectiveChart_isOpenEmbedding C.perm
  have hC : Continuous E :=
    ((((continuous_subtype_val.comp hOpen.continuous).comp continuous_fst).prodMk
      (hB.continuous.comp continuous_snd)).comp continuous_subtype_val).subtype_mk _
  have hComp : IsEmbedding (normalizationComplexPointCoordinates ∘ E) := by
    have hProd := hOpen.isEmbedding.prodMap hB.isEmbedding
    exact hProd.comp IsEmbedding.subtypeVal
  have hEmbed : IsEmbedding E :=
    IsEmbedding.of_comp hC normalizationComplexPointCoordinates_isEmbedding.continuous hComp
  have hRange : range E = normalizationComplexProjection ⁻¹' (a '' C.complexBaseDomain) := by
    ext q
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.val.1, t.property.1, (hComm t).symm⟩
    · rintro ⟨z, hZ, hz⟩
      have hQ : q.val.1 = (a z).val := congrArg Subtype.val hz.symm
      obtain ⟨t, ht, hRight⟩ := C.normalizationComplexPoint_has_cubicCoordinates a ha q ⟨z, hZ⟩ hQ
      refine ⟨t, Subtype.ext (Prod.ext ?_ hRight.symm)⟩
      exact (congrArg (fun z => (a z).val) ht).trans hQ.symm
  refine ⟨E, ⟨hEmbed, ?_⟩, hComm, hRange⟩
  rw [hRange]
  exact ((hOpen.isOpenMap _ C.isOpen_complexBaseDomain).preimage normalizationComplexProjection_continuous)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every point of the normalized projective model lies in an open
chart identified with the corresponding transverse cubic solution set. -/
theorem normalizationComplexPoint_has_cubicChart (q : normalizationComplexPoints) :
    ∃ (i : MaximalChart) (C : ExplicitBranchTransverseChart ℂ i)
      (a : V → toricComplexPoints) (E : C.complexPolynomialSolutions → normalizationComplexPoints)
      (t : C.complexPolynomialSolutions),
      IsOpenEmbedding a ∧ IsOpenEmbedding E ∧ E t = q ∧
      (∀ u, normalizationComplexProjection (E u) = a u.val.1) ∧
      (∀ z, (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) ≫ p =
        complexProjectiveSchemePoint I (a z).val) := by
  let y := normalizationComplexProjection q
  obtain ⟨i, hi⟩ := toricComplexPoints_exists_mem_vertex_chart y
  obtain ⟨a, ha, hA, hRange⟩ := toricComplexPoints_has_vertex_chart i
  obtain ⟨z, hz⟩ : y ∈ range a := (congrArg (fun T => y ∈ T) hRange).mpr hi
  let x := complexAffineEvaluationPrime z
  obtain ⟨C, hC⟩ := hBranchNormalization_transverse_neighbourhood ℂ i x hBranchComplexCubeRoot_primitive
  letI := C.chartOpenImmersion
  change hBranchPolynomialChart ℂ i x ∈ C.chart ''ᵁ ⊤ at hC
  rw [C.chart.image_top_eq_opensRange] at hC
  obtain ⟨w, hw⟩ := hC
  have hDomain : z ∈ C.complexBaseDomain := by
    refine ⟨w, ?_⟩
    change (Spec.map C.polyRestriction) w = x
    apply (hBranchPolynomialChart ℂ i).isOpenEmbedding.injective
    change (Spec.map C.polyRestriction ≫ hBranchPolynomialChart ℂ i) w = _
    rw [C.polyRestriction_comp]
    exact hw
  obtain ⟨E, hE, hPr, hERange⟩ := C.complexPolynomialSolutions_has_normalizationChart a ha hA
  have hIn : q ∈ range E := by
    rw [hERange]
    exact ⟨z, hDomain, hz⟩
  obtain ⟨t, ht⟩ := hIn
  exact ⟨i, C, a, E, t, ha, hE, ht, hPr, hA⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Ordinary complex points of the actual normalization are locally
homeomorphic to complex three-space. -/
theorem normalizationComplexPoint_has_openChart (q : normalizationComplexPoints) :
    ∃ e : OpenPartialHomeomorph normalizationComplexPoints V, q ∈ e.source := by
  obtain ⟨i, C, _, E, t, _, hE, rfl, _, _⟩ := normalizationComplexPoint_has_cubicChart q
  obtain ⟨e, ht⟩ := C.complexPolynomialSolutions_has_openChart t
  letI : Nonempty C.complexPolynomialSolutions := ⟨t⟩
  let A := hE.toOpenPartialHomeomorph E
  refine ⟨A.symm.trans e, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨?_, ?_⟩
  · change E t ∈ A.target
    rw [hE.toOpenPartialHomeomorph_target]
    exact mem_range_self t
  · change A.symm (E t) ∈ e.source
    rwa [hE.toOpenPartialHomeomorph_left_inv E]

end

end Uniruledness.AbelianCover
