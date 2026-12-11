import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Constructions.SumProd
import Uniruledness.AbelianCover.AnalyticCubicBaseOpenMap
import Uniruledness.AbelianCover.ExplicitBranchComplexSolutionOpenCharts
import Uniruledness.AbelianCover.NormalizationComplexCubicPointCharts

/-!
# Transverse cubic charts in the ordinary topology of the normalized cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Set Topology Uniruledness.AppendixA
open scoped Topology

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
theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_normalizationChart_with_projective_coordinates
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i)
    (a : V → toricComplexPoints) (hOpen : IsOpenEmbedding a)
    (ha : ∀ z, (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) ≫ p =
      complexProjectiveSchemePoint I (a z).val) :
    ∃ E : C.complexPolynomialSolutions → normalizationComplexPoints,
      IsOpenEmbedding E ∧ (∀ q, normalizationComplexProjection (E q) = a q.val.1) ∧
      (∀ q, (E q).val.2 = branchComplexProjectiveChart C.perm q.val.2) ∧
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
  refine ⟨E, ⟨hEmbed, ?_⟩, hComm, fun _ => rfl, hRange⟩
  rw [hRange]
  exact ((hOpen.isOpenMap _ C.isOpen_complexBaseDomain).preimage normalizationComplexProjection_continuous)

theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_normalizationChart
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i)
    (a : V → toricComplexPoints) (hOpen : IsOpenEmbedding a)
    (ha : ∀ z, (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) ≫ p =
      complexProjectiveSchemePoint I (a z).val) :
    ∃ E : C.complexPolynomialSolutions → normalizationComplexPoints,
      IsOpenEmbedding E ∧ (∀ q, normalizationComplexProjection (E q) = a q.val.1) ∧
      range E = normalizationComplexProjection ⁻¹' (a '' C.complexBaseDomain) := by
  obtain ⟨E, hE, hComm, _, hRange⟩ :=
    C.complexPolynomialSolutions_has_normalizationChart_with_projective_coordinates a hOpen ha
  exact ⟨E, hE, hComm, hRange⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every toric complex point belongs to a transverse affine domain
inside one of the ordinary vertex charts. -/
theorem toricComplexPoint_has_transverseChart (y : toricComplexPoints) :
    ∃ (i : MaximalChart) (C : ExplicitBranchTransverseChart ℂ i)
      (a : V → toricComplexPoints) (z : C.complexBaseDomain),
      IsOpenEmbedding a ∧ a z.val = y ∧
      (∀ z, (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) ≫ p =
        complexProjectiveSchemePoint I (a z).val) := by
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
  exact ⟨i, C, a, ⟨z, hDomain⟩, ha, hz, hA⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every point of the normalized projective model lies in an open
chart identified with the corresponding transverse cubic solution set. -/
theorem normalizationComplexPoint_has_cubicChart_with_projective_coordinates (q : normalizationComplexPoints) :
    ∃ (i : MaximalChart) (C : ExplicitBranchTransverseChart ℂ i)
      (a : V → toricComplexPoints) (E : C.complexPolynomialSolutions → normalizationComplexPoints)
      (t : C.complexPolynomialSolutions),
      IsOpenEmbedding a ∧ IsOpenEmbedding E ∧ E t = q ∧
      (∀ u, normalizationComplexProjection (E u) = a u.val.1) ∧
      (∀ u, (E u).val.2 = branchComplexProjectiveChart C.perm u.val.2) ∧
      (∀ z, (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) ≫ p =
        complexProjectiveSchemePoint I (a z).val) := by
  obtain ⟨i, C, a, z, ha, hz, hA⟩ := toricComplexPoint_has_transverseChart (normalizationComplexProjection q)
  obtain ⟨E, hE, hPr, hB, hERange⟩ :=
    C.complexPolynomialSolutions_has_normalizationChart_with_projective_coordinates a ha hA
  have hIn : q ∈ range E := by
    rw [hERange]
    exact ⟨z.val, z.property, hz⟩
  obtain ⟨t, ht⟩ := hIn
  exact ⟨i, C, a, E, t, ha, hE, ht, hPr, hB, hA⟩

theorem normalizationComplexPoint_has_cubicChart (q : normalizationComplexPoints) :
    ∃ (i : MaximalChart) (C : ExplicitBranchTransverseChart ℂ i)
      (a : V → toricComplexPoints) (E : C.complexPolynomialSolutions → normalizationComplexPoints)
      (t : C.complexPolynomialSolutions),
      IsOpenEmbedding a ∧ IsOpenEmbedding E ∧ E t = q ∧
      (∀ u, normalizationComplexProjection (E u) = a u.val.1) ∧
      (∀ z, (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) ≫ p =
        complexProjectiveSchemePoint I (a z).val) := by
  obtain ⟨i, C, a, E, t, ha, hE, ht, hPr, _, hA⟩ :=
    normalizationComplexPoint_has_cubicChart_with_projective_coordinates q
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

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each toric complex point has a point of the normalized cover over it. -/
theorem normalizationComplexProjection_surjective : Function.Surjective normalizationComplexProjection := by
  intro y
  obtain ⟨i, C, a, z, ha, hz, hA⟩ := toricComplexPoint_has_transverseChart y
  letI := C.ground
  let d := MvPolynomial.aeval z.val (hBranchPolynomialSection ℂ i (C.perm 3))
  let s (j : Fin 3) := MvPolynomial.aeval z.val (hBranchPolynomialSection ℂ i (C.perm j.castSucc))
  obtain ⟨g, hZ, _⟩ := (C.complexBaseDomain_iff_existsUnique z.val).mp z.property
  have hd : d ≠ 0 := by
    have h := C.eval_branchSections g (C.perm 3)
    rw [hZ, C.denominator_eq] at h
    change g ↑C.denominator = d at h
    rw [← h]
    exact isUnit_iff_ne_zero.mp (C.denominator.isUnit.map g)
  have hRoot (j : Fin 3) : ∃ u : ℂ, u ^ 3 = s j / d :=
    IsAlgClosed.exists_pow_nat_eq (s j / d) (by decide)
  choose u hu using hRoot
  let q : C.complexPolynomialSolutions := ⟨(z.val, u), z.property, hd, hu⟩
  obtain ⟨E, _, hE, _⟩ := C.complexPolynomialSolutions_has_normalizationChart a ha hA
  exact ⟨E q, (hE q).trans hz⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Near an arbitrary complex point, the actual normalization
projection in the ordinary complex topology has the mixed cubic normal form. -/
theorem normalizationComplexProjection_has_local_cubicNormalForm (q : normalizationComplexPoints) :
    ∃ (B : Finset (Fin 3)) (a : V → toricComplexPoints)
      (e : OpenPartialHomeomorph V V) (chart : OpenPartialHomeomorph normalizationComplexPoints V),
      IsOpenEmbedding a ∧ q ∈ chart.source ∧ ∀ᶠ v in 𝓝 (chart q),
        mixedCubicBaseCoordinates B v ∈ e.target ∧
        normalizationComplexProjection (chart.symm v) = a (e.symm (mixedCubicBaseCoordinates B v)) := by
  obtain ⟨i, C, a, E, t, ha, hE, rfl, hProj, _⟩ := normalizationComplexPoint_has_cubicChart q
  obtain ⟨B, e, g, ht, hBase, _, hNormal⟩ := C.complexPolynomialSolutions_has_openChart_with_baseProjection t
  letI : Nonempty C.complexPolynomialSolutions := ⟨t⟩
  let A := hE.toOpenPartialHomeomorph E
  let chart := A.symm.trans g
  have hT : E t ∈ A.target := by
    rw [hE.toOpenPartialHomeomorph_target]
    exact mem_range_self t
  have hInv : A.symm (E t) = t := by rw [hE.toOpenPartialHomeomorph_left_inv E]
  refine ⟨B, a, e, chart, ha, ?_, ?_⟩
  · change E t ∈ A.symm.source ∩ A.symm ⁻¹' g.source
    refine ⟨hT, ?_⟩
    change A.symm (E t) ∈ g.source
    rwa [hInv]
  · have hC : chart (E t) = g t := congrArg g hInv
    rw [hC]
    have ht' : (g.symm (g t)).val.1 ∈ e.source := by rw [g.left_inv ht]; exact hBase
    have hNear : ∀ᶠ v in 𝓝 (g t), (g.symm v).val.1 ∈ e.source :=
      ((continuous_fst.comp continuous_subtype_val).continuousAt.comp
        (g.symm.continuousAt (g.map_source ht))).eventually (e.open_source.eventually_mem ht')
    filter_upwards [hNormal, hNear] with v hv hV
    refine ⟨hv ▸ e.map_source hV, ?_⟩
    change normalizationComplexProjection (E (g.symm v)) = a (e.symm (mixedCubicBaseCoordinates B v))
    rw [hProj, ← hv, e.left_inv hV]

theorem normalizationComplexProjection_isOpenMap : IsOpenMap normalizationComplexProjection :=
  isOpenMap_of_local_cubicNormalForm normalizationComplexProjection normalizationComplexProjection_has_local_cubicNormalForm

theorem normalizationComplexProjection_isOpenQuotientMap : IsOpenQuotientMap normalizationComplexProjection where
  continuous := normalizationComplexProjection_continuous
  isOpenMap := normalizationComplexProjection_isOpenMap
  surjective := normalizationComplexProjection_surjective

end

end Uniruledness.AbelianCover
