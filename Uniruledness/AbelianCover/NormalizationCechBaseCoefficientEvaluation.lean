import Uniruledness.AbelianCover.NormalizationAffineOpenSections
import Uniruledness.AbelianCover.NormalizationCechCharacterFrames
import Uniruledness.AbelianCover.NormalizationCharacterCechRationalMap
import Uniruledness.AbelianCover.NormalizationRayZeroProjectionCharts
import Uniruledness.AbelianCover.ToricVertexMonomialJacobian

/-!
# Evaluation of pulled-back toric coefficients on the normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

noncomputable section

local instance baseCoefficientEvalIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance baseCoefficientEvalCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev X := toricScheme ℂ
private abbrev n := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev V := Fin 3 → ℂ
private abbrev U (J : Finset MaximalChart) := J.inf (toricCechChartOpen ℂ)
private abbrev R (J : Finset MaximalChart) := ChartRing ℂ (cechCommonRays J)

/-- Evaluate a base coefficient of the finite intersection at an actual complex point. -/
def normalizationCechBaseCoefficientEvaluation (J : Finset MaximalChart)
    (i : MaximalChart) (hi : i ∈ J) (q : normalizationComplexPoints)
    (hq : normalizationComplexPointSupport q ∈ n ⁻¹ᵁ U J) : R J →+* ℂ :=
  (normalizationAffineOpenEvaluation ((toricCechIntersection_isAffine ℂ J ⟨i, hi⟩).preimage n)
    q hq).comp (normalizationCechBaseCoefficient J i hi).toRingHom

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationCechBaseCoefficientEvaluation_chart (J : Finset MaximalChart)
    (i : MaximalChart) (hi : i ∈ J) (q : normalizationComplexPoints)
    (hq : normalizationComplexPointSupport q ∈ n ⁻¹ᵁ U J) (z : V)
    (hZ : normalizationComplexProjection q = toricComplexVertexMap i z) :
    (normalizationCechBaseCoefficientEvaluation J i hi q hq).comp
        (restrictChartRing ℂ (fun _ hm => mem_cechCommonRays.mp hm i hi)).toRingHom =
      toricComplexChartEvaluation i z := by
  let s := cechCommonFace J ⟨i, hi⟩
  let h := cechFaceOpen_eq ℂ J ⟨i, hi⟩
  let hs : s.val ⊆ chartFacets i := fun _ hm => mem_cechCommonRays.mp hm i hi
  let j := toricFaceInclusion ℂ s
  let k := maximalChartInclusion ℂ i
  letI : IsOpenImmersion j := toricFaceInclusion_isOpenImmersion ℂ s
  letI : IsOpenImmersion k := maximalChartInclusion_isOpenImmersion ℂ i
  let hA := toricCechIntersection_isAffine ℂ J ⟨i, hi⟩
  let hB : IsAffineOpen (toricFaceOpen ℂ s) := h.symm ▸ hA
  let hW := hA.preimage n
  let e := CommRingCat.ofHom (normalizationCechBaseCoefficientEvaluation J i hi q hq)
  let a := CommRingCat.ofHom (restrictChartRing ℂ hs).toRingHom
  let g := CommRingCat.ofHom (toricComplexChartEvaluation i z)
  let c := (affineChartCoordinates j).hom
  let r := X.presheaf.map (eqToHom (congrArg op h))
  have hRes : Spec.map r ≫ hB.fromSpec = hA.fromSpec := by
    change Spec.map (X.presheaf.map (eqToHom (congrArg op h))) ≫ hB.fromSpec = hA.fromSpec
    rw [show eqToHom (congrArg op h) = (homOfLE h.ge).op from Subsingleton.elim _ _]
    exact hB.map_fromSpec hA _
  have hPull : Spec.map (n.appLE (U J) (n ⁻¹ᵁ U J) le_rfl) ≫ hA.fromSpec = hW.fromSpec ≫ n :=
    hA.SpecMap_appLE_fromSpec n hW le_rfl
  have hProj : Spec.map e ≫ j = (normalizationComplexPointEquiv.symm q).val ≫ n := by
    let ev := CommRingCat.ofHom (normalizationAffineOpenEvaluation hW q hq)
    change Spec.map ((c ≫ r) ≫ n.appLE (U J) (n ⁻¹ᵁ U J) le_rfl ≫ ev) ≫ j = _
    have hc : Spec.map c ≫ j = hB.fromSpec := affineChartCoordinates_fromSpec j hB
    simp only [Spec.map_comp, Category.assoc]
    rw [hc, hRes, hPull, ← Category.assoc]
    exact congrArg (fun u : Spec (CommRingCat.of ℂ) ⟶ _ => u ≫ n)
      (normalizationAffineOpenEvaluation_spec hW q hq)
  have hM : (normalizationComplexPointEquiv.symm q).val ≫ n = Spec.map g ≫ k := by
    rw [normalizationComplexPoint_projectionMorphism_in_vertex q i z hZ,
      hBranchPolynomialChart, ← Category.assoc, complexAffinePoint, ← Spec.map_comp]
    rfl
  have hComp : Spec.map (a ≫ e) ≫ k = Spec.map g ≫ k := by
    rw [Spec.map_comp, Category.assoc]
    change Spec.map e ≫ faceMap ℂ hs ≫ k = _
    rw [faceMap_comp_maximalChartInclusion, hProj, hM]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono k).mp hComp))

set_option maxHeartbeats 7300000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationCechBaseCoefficientEvaluation_coordinate (J : Finset MaximalChart)
    (i : MaximalChart) (hi : i ∈ J) (q : normalizationComplexPoints)
    (hq : normalizationComplexPointSupport q ∈ n ⁻¹ᵁ U J) (z : V)
    (hZ : normalizationComplexProjection q = toricComplexVertexMap i z) (t : Fin 3) :
    normalizationCechBaseCoefficientEvaluation J i hi q hq
        (restrictChartRing ℂ (fun _ hm => mem_cechCommonRays.mp hm i hi) (chartCoordinateMonomial ℂ i t)) =
      z t := by
  have h := DFunLike.congr_fun (normalizationCechBaseCoefficientEvaluation_chart J i hi q hq z hZ)
    (chartCoordinateMonomial ℂ i t)
  change _ = MvPolynomial.aeval z (maximalChartRingEquiv ℂ i (chartCoordinateMonomial ℂ i t)) at h
  rw [maximalChartRingEquiv_coordinateMonomial, MvPolynomial.aeval_X] at h
  exact h

end

end Uniruledness.AbelianCover
