import Uniruledness.AbelianCover.ExplicitNormalizationLocalProjective
import Uniruledness.AbelianCover.ExplicitBranchPolynomialFractionField
import Uniruledness.AbelianCover.TransverseChartGenericRadicals

/-!
# The common generic point in the actual transverse cubic spectra
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance transverseGenericSpecIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

variable [CharZero (F K)]

private abbrev L := KummerField (hBranchRatio K)
private abbrev n := toricKummerCoverMap K (hBranchRatio K)

variable {i : MaximalChart} (C : ExplicitBranchTransverseChart K i)

private abbrev Cb := BranchCubicQuotient (C.branchSections ∘ C.perm)

/-- The transverse cubic equations are evaluated using the common
generic Kummer field, with the choice of roots fixed across charts. -/
def ExplicitBranchTransverseChart.genericCubicEvaluation {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    Cb K C →+* L K := by
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  let f := (affineChartFunctionFieldMap C.chart).hom
  let s := C.branchSections
  let e := branchCubicQuotientRelabelEquiv s C.perm C.denominator C.denominator_eq
  exact (ExplicitBranchTransverseChart.projectiveGenericEquiv K C hζ).toRingHom.comp
    ((branchAlgebraMap f s).comp e.toRingHom)

theorem ExplicitBranchTransverseChart.genericCubicEvaluation_root {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) (j : Fin 3) :
    ExplicitBranchTransverseChart.genericCubicEvaluation K C hζ (branchQuotientRoot (C.branchSections ∘ C.perm) j) =
      hBranchProjectiveGenericCoordinates K hζ (C.perm j.castSucc) /
        hBranchProjectiveGenericCoordinates K hζ (C.perm 3) :=
  ExplicitBranchTransverseChart.projectiveGenericEquiv_root K C hζ j

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The generic cubic evaluation preserves the ground constants of the
actual chart, with the ground map of the toric function field. -/
theorem ExplicitBranchTransverseChart.genericCubicEvaluation_ground
    {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) (a : K) :
    letI := C.ground
    ExplicitBranchTransverseChart.genericCubicEvaluation K C hζ
      (algebraMap C.ring (Cb K C) (algebraMap K C.ring a)) =
      algebraMap (F K) (L K) (hBranchGroundFieldMap K a) := by
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  letI := C.ground
  letI := ExplicitBranchTransverseChart.polyRestriction_isOpenImmersion K C
  let P := MvPolynomial (Fin 3) K
  let s := C.branchSections
  let f := (affineChartFunctionFieldMap C.chart).hom
  let e := branchCubicQuotientRelabelEquiv s C.perm C.denominator C.denominator_eq
  let χ := ExplicitBranchTransverseChart.projectiveGenericEquiv K C hζ
  have hc : CommRingCat.ofHom (algebraMap K P) ≫ C.polyRestriction =
      CommRingCat.ofHom (algebraMap K C.ring) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← hBranchPolynomialChart_comp K i, ← Category.assoc,
      C.polyRestriction_comp, C.overGround]
  have hf : f (algebraMap K C.ring a) = hBranchGroundFieldMap K a := by
    let r := algebraMap K P a
    have h := ConcreteCategory.congr_hom
      (affineChartFunctionFieldMap_restrict (hBranchPolynomialChart K i)
        C.polyRestriction C.chart C.polyRestriction_comp) r
    change f (C.polyRestriction r) = hBranchPolynomialFieldMap K i r at h
    rw [show C.polyRestriction r = algebraMap K C.ring a from ConcreteCategory.congr_hom hc a] at h
    exact h.trans (hBranchPolynomialFieldMap_constant K i a)
  change χ (branchAlgebraMap f s (e (algebraMap C.ring (Cb K C) (algebraMap K C.ring a)))) = _
  rw [e.commutes, branchAlgebraMap_algebraMap, χ.commutes, hf]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A transverse chart of the actual normalization has its cubic
coordinate model with both the given base projection and the given
generic field evaluation. -/
theorem ExplicitBranchTransverseChart.has_genericCubicSpecChart {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    letI := C.chartOpenImmersion
    let U := C.chart ''ᵁ ⊤
    let V := n K ⁻¹ᵁ U
    ∃ e : V.toScheme ≅ Spec (CommRingCat.of (Cb K C)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap C.ring (Cb K C))) ≫ C.chart =
        (n K ∣_ U) ≫ U.ι ∧
      Spec.map (CommRingCat.ofHom (ExplicitBranchTransverseChart.genericCubicEvaluation K C hζ)) ≫
        e.inv ≫ V.ι = extensionToNormalization (X K) (L K) := by
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  letI := ExplicitBranchTransverseChart.characterAlgebra_isIntegrallyClosed K C
  let χ := ExplicitBranchTransverseChart.projectiveGenericEquiv K C hζ
  let s := C.branchSections
  let e := branchCubicQuotientRelabelEquiv s C.perm C.denominator C.denominator_eq
  let E := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  let f := (affineChartFunctionFieldMap C.chart).hom
  let r := χ.toRingHom.comp (branchAlgebraMap f s)
  obtain ⟨j, hJ, hG⟩ := branchNormalization_has_characterSpecChart_withGenericPoint
    (X K) (L K) C.ring C.chart s χ
  refine ⟨j ≪≫ E, ?_, ?_⟩
  · have hE : E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap C.ring (Cb K C))) =
        Spec.map (CommRingCat.ofHom (algebraMap C.ring (BranchAlgebra s))) := by
      change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ _ = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext e.commutes)
    simp only [Iso.trans_hom, Category.assoc]
    rw [← Category.assoc E.hom, hE]
    exact hJ
  · have hE : Spec.map (CommRingCat.ofHom (ExplicitBranchTransverseChart.genericCubicEvaluation K C hζ)) =
        Spec.map (CommRingCat.ofHom r) ≫ E.hom := by
      change Spec.map (CommRingCat.ofHom (r.comp e.toRingHom)) =
        Spec.map (CommRingCat.ofHom r) ≫ Spec.map (CommRingCat.ofHom e.toRingHom)
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp only [hE, Iso.trans_inv, Category.assoc, E.hom_inv_id_assoc]
    exact hG

end

end Uniruledness.AbelianCover
