import Uniruledness.AbelianCover.NormalizationAnalyticCharacterFrames
import Uniruledness.AbelianCover.NormalizationCechCharacterFrames
import Uniruledness.AbelianCover.NormalizationCharacterCechRationalMap
import Uniruledness.AbelianCover.NormalizationComplexAffineRegularCharts
import Uniruledness.AbelianCover.NormalizationCubicCharacterEvaluation
import Uniruledness.AbelianCover.NormalizationGenericSectionEvaluation

/-!
# The algebraic character frames evaluate to the analytic frames
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

local instance frameEvaluationIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance frameEvaluationCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev V := Fin 3 → ℂ
private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev n := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev U (J : Finset MaximalChart) := J.inf (toricCechChartOpen ℂ)

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem toricVertex_has_transverseDomain (i : MaximalChart) (z : V) :
    ∃ C : ExplicitBranchTransverseChart ℂ i, z ∈ C.complexBaseDomain := by
  let x := complexAffineEvaluationPrime z
  obtain ⟨C, hC⟩ := hBranchNormalization_transverse_neighbourhood ℂ i x hBranchComplexCubeRoot_primitive
  letI := C.chartOpenImmersion
  change hBranchPolynomialChart ℂ i x ∈ C.chart ''ᵁ ⊤ at hC
  rw [C.chart.image_top_eq_opensRange] at hC
  obtain ⟨w, hw⟩ := hC
  refine ⟨C, w, ?_⟩
  change (Spec.map C.polyRestriction) w = x
  apply (hBranchPolynomialChart ℂ i).isOpenEmbedding.injective
  change (Spec.map C.polyRestriction ≫ hBranchPolynomialChart ℂ i) w = _
  rw [C.polyRestriction_comp]
  exact hw

set_option maxRecDepth 3072 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationVertexCharacterFrame_evaluation (i : MaximalChart)
    (z : V) (q : normalizationComplexPoints)
    (hZ : normalizationComplexProjection q = toricComplexVertexMap i z)
    (hq : normalizationComplexPointSupport q ∈ n ⁻¹ᵁ U {i}) (a : CoverCharacter) :
    normalizationAffineOpenEvaluation
        ((toricCechIntersection_isAffine ℂ {i} (by simp)).preimage n) q hq
        (normalizationCechCharacterFrame {i} i (by simp) a) =
      normalizationVertexCharacterFrameValue i z q hZ a := by
  obtain ⟨C, hC⟩ := toricVertex_has_transverseDomain i z
  let vertex := toricComplexVertexMap i
  obtain ⟨E, _, hBase, hRad, hRange⟩ :=
    C.complexPolynomialSolutions_has_normalizationChart_with_projective_coordinates
      vertex (toricComplexVertexMap_openEmbedding i) (toricComplexVertexMap_schemePoint i)
  have hIn : q ∈ range E := by
    rw [hRange]
    exact ⟨z, hC, hZ.symm⟩
  obtain ⟨t, ht⟩ := hIn
  letI := C.ground
  let B := BranchCubicQuotient (C.branchSections ∘ C.perm)
  obtain ⟨j, _, hEvaluation, hProj, hGeneric⟩ :=
    C.complexPolynomialSolutions_has_affineRegularModel_withGenericPoint vertex E hBase hRad
      (toricComplexVertexMap_schemePoint i)
  have hCoord : t.val.1 = z :=
    (toricComplexVertexMap_openEmbedding i).injective ((hBase t).symm.trans (ht ▸ hZ))
  have hSub : range j ⊆ n ⁻¹ᵁ U {i} := by
    letI : IsOpenImmersion (maximalChartInclusion ℂ i) := maximalChartInclusion_isOpenImmersion ℂ i
    rintro _ ⟨y, rfl⟩
    change (j ≫ n) y ∈ U {i}
    rw [hProj]
    let x := Spec.map (CommRingCat.ofHom (algebraMap C.ring B)) y
    change C.chart x ∈ U {i}
    rw [← C.polyRestriction_comp]
    change (Spec.map C.polyRestriction ≫ hBranchPolynomialChart ℂ i) x ∈
      ({i} : Finset MaximalChart).inf (toricCechChartOpen ℂ)
    rw [Finset.inf_singleton]
    change (Spec.map C.polyRestriction ≫ hBranchPolynomialChart ℂ i) x ∈
      (maximalChartInclusion ℂ i).opensRange
    rw [hBranchPolynomialChart, ← Category.assoc]
    exact ⟨_, rfl⟩
  letI : Nonempty (U {i}) := ⟨⟨n (normalizationComplexPointSupport q), hq⟩⟩
  have hValue := normalizationAffineOpenEvaluation_of_genericValue j
    (C.genericCubicEvaluation ℂ hBranchComplexCubeRoot_primitive) C.genericCubicEvaluation_injective
    hGeneric (U {i}) (toricCechIntersection_isAffine ℂ {i} (by simp)) hSub q hq
    (C.complexCubicQuotientEvaluation t) (by rw [← ht]; exact (hEvaluation t).symm)
    (normalizationCechCharacterFrame {i} i (by simp) a) (C.cubicCharacterBasis a)
    ((C.genericCubicEvaluation_characterBasis a).trans
      (normalizationCechCharacterFrame_toField {i} i (by simp) a).symm)
  rw [hValue, C.complexCubicQuotientEvaluation_characterBasis]
  let d := MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm 3))
  let roots := branchComplexRadicalVector C.perm t.val.2
  have hRoots : roots ≠ 0 := branchComplexRadicalVector_ne_zero C.perm t.val.2
  let D : VertexCharacterFrameData i z q := {
    roots := roots
    roots_ne_zero := hRoots
    scale := d
    projective_eq := by rw [← branchComplexProjectiveChart_eq_mk_radicalVector, ← ht, hRad]
    cubes := by
      intro b
      obtain ⟨k, rfl⟩ := C.perm.surjective b
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp [roots, d]
      · change d * branchComplexRadicalVector C.perm t.val.2 (C.perm k.castSucc) ^ 3 = _
        rw [branchComplexRadicalVector_numerator]
        have hn : MvPolynomial.aeval t.val.1 (hBranchPolynomialSection ℂ i (C.perm 3)) ≠ 0 :=
          t.property.2.1
        have hs : t.val.2 k ^ 3 =
            MvPolynomial.aeval t.val.1 (hBranchPolynomialSection ℂ i (C.perm k.castSucc)) /
              MvPolynomial.aeval t.val.1 (hBranchPolynomialSection ℂ i (C.perm 3)) :=
          t.property.2.2 k
        rw [hCoord] at hn hs
        have hCube := (eq_div_iff hn).mp hs
        exact (mul_comm _ _).trans hCube }
  rw [normalizationVertexCharacterFrameValue_eq i z q hZ D a, hCoord]
  change d ^ characterDegree a * _ = d ^ characterDegree a *
    (∏ b, branchComplexRadicalVector C.perm t.val.2 b ^ branchResidue a b)
  congr 1
  rw [← Fintype.prod_equiv C.perm (fun k =>
    branchComplexRadicalVector C.perm t.val.2 (C.perm k) ^ branchResidue a (C.perm k)) _ (fun _ => rfl)]
  conv_rhs => rw [Fin.prod_univ_castSucc]
  simp only [branchComplexRadicalVector_numerator, branchComplexRadicalVector_denominator,
    show Fin.last 3 = (3 : Fin 4) from rfl, one_pow, mul_one]
  rfl

set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- At each actual complex point, the algebraic frame on the finite
intersection agrees with its homogeneous radical expression. -/
theorem normalizationCechCharacterFrame_evaluation (J : Finset MaximalChart)
    (i : MaximalChart) (hi : i ∈ J) (z : V) (q : normalizationComplexPoints)
    (hZ : normalizationComplexProjection q = toricComplexVertexMap i z)
    (hq : normalizationComplexPointSupport q ∈ n ⁻¹ᵁ U J) (a : CoverCharacter) :
    normalizationAffineOpenEvaluation
        ((toricCechIntersection_isAffine ℂ J ⟨i, hi⟩).preimage n) q hq
        (normalizationCechCharacterFrame J i hi a) =
      normalizationVertexCharacterFrameValue i z q hZ a := by
  let h : ({i} : Finset MaximalChart) ⊆ J := Finset.singleton_subset_iff.mpr hi
  let hs := n.preimage_mono (cechOpen_le ℂ h)
  let hA := (toricCechIntersection_isAffine ℂ {i} (by simp)).preimage n
  let hB := (toricCechIntersection_isAffine ℂ J ⟨i, hi⟩).preimage n
  rw [← normalizationCechCharacterFrame_restrict h i (by simp) a]
  exact (normalizationAffineOpenEvaluation_restrict hA hB hs q hq
    (normalizationCechCharacterFrame {i} i (by simp) a)).trans
      (normalizationVertexCharacterFrame_evaluation i z q hZ (hs hq) a)

end

end Uniruledness.AbelianCover
