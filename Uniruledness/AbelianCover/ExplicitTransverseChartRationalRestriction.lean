import Uniruledness.AbelianCover.ExplicitBranchPolynomialFractionField
import Uniruledness.AbelianCover.ExplicitToricKummerSmooth
import Uniruledness.AbelianCover.NormalizationFieldGroundComparison
import Uniruledness.AbelianCover.ToricRationalCanonicalVolume

/-!
# Rational values of the actual transverse charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance transverseRationalIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance transverseRationalMaximalImmersion (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i

private abbrev F := (toricScheme K).functionField

local instance transverseRationalGround : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

/-- The chart map to the function field is compatible with the original
polynomial presentation of the maximal chart. -/
theorem hBranchPolynomialFieldMap_maximalChart (i : MaximalChart) (a : ChartRing K (chartFacets i)) :
    hBranchPolynomialFieldMap K i (maximalChartRingEquiv K i a) =
      branchLogFaceFieldMap K (maximalFace i) a := by
  let e := maximalChartRingEquiv K i
  let p := CommRingCat.ofHom e.toRingHom
  let E := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  letI : IsOpenImmersion (Spec.map p) := inferInstanceAs (IsOpenImmersion E.hom)
  letI : IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i
  exact ConcreteCategory.congr_hom
    (affineChartFunctionFieldMap_restrict (maximalChartInclusion K i) p (hBranchPolynomialChart K i) rfl)
    a

theorem hBranchPolynomialFieldMap_X (i : MaximalChart) (j : Fin 3) :
    hBranchPolynomialFieldMap K i (MvPolynomial.X j) =
      branchLogFaceFieldMap K (maximalFace i) (chartCoordinateMonomial K i j) := by
  simpa only [maximalChartRingEquiv_coordinateMonomial] using
    hBranchPolynomialFieldMap_maximalChart K i (chartCoordinateMonomial K i j)

variable [CharZero (F K)]

/-- The affine coordinate ring of the transverse neighbourhood in
the common toric function field. -/
def ExplicitBranchTransverseChart.functionFieldMap {i : MaximalChart} (C : ExplicitBranchTransverseChart K i) :
    C.ring →+* F K := by
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  exact (affineChartFunctionFieldMap C.chart).hom

theorem ExplicitBranchTransverseChart.functionFieldMap_poly {i : MaximalChart}
    (C : ExplicitBranchTransverseChart K i) (r : MvPolynomial (Fin 3) K) :
    C.functionFieldMap K (C.polyRestriction.hom r) = hBranchPolynomialFieldMap K i r := by
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  letI : IsOpenImmersion (Spec.map C.polyRestriction ≫ hBranchPolynomialChart K i) :=
    C.polyRestriction_comp.symm ▸ C.chartOpenImmersion
  letI : IsOpenImmersion (Spec.map C.polyRestriction) :=
    IsOpenImmersion.of_comp (Spec.map C.polyRestriction) (hBranchPolynomialChart K i)
  exact ConcreteCategory.congr_hom
    (affineChartFunctionFieldMap_restrict (hBranchPolynomialChart K i) C.polyRestriction C.chart
      C.polyRestriction_comp) r

theorem ExplicitBranchTransverseChart.functionFieldMap_branch {i : MaximalChart}
    (C : ExplicitBranchTransverseChart K i) (j : Fin 4) :
    C.functionFieldMap K (C.branchSections j) = hBranchFunctionFieldValue K i j := by
  rw [C.branchSections_eq, Function.comp_apply, C.functionFieldMap_poly]
  exact hBranchPolynomialSection_functionField K i j

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
theorem ExplicitBranchTransverseChart.functionFieldMap_constant {i : MaximalChart}
    (C : ExplicitBranchTransverseChart K i) (r : K) :
    letI := C.ground
    C.functionFieldMap K (algebraMap K C.ring r) = hBranchGroundFieldMap K r := by
  let X := toricScheme K
  let f := toricStructureMap K
  letI := C.ground
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  have h₁ := normalizationFieldGroundHom_chart K X (F K) f C.ring C.chart C.overGround
  have h₀ := normalizationFieldGroundHom_chart K X (F K) f _ (hBranchPolynomialChart K 0)
    (hBranchPolynomialChart_comp K 0)
  exact ConcreteCategory.congr_hom (h₁.symm.trans h₀) r

set_option backward.isDefEq.respectTransparency false in
/-- The differential basis on a transverse chart has precisely the
original toric chart basis as its image in the function field. -/
theorem ExplicitBranchTransverseChart.cotangentFrame_rational {i : MaximalChart}
    (C : ExplicitBranchTransverseChart K i) (j : Fin 3) :
    letI := C.ground
    letI : Algebra C.ring (F K) := (C.functionFieldMap K).toAlgebra
    letI : IsScalarTower K C.ring (F K) :=
      IsScalarTower.of_algebraMap_eq (fun r => (C.functionFieldMap_constant K r).symm)
    KaehlerDifferential.map K K C.ring (F K) (C.cotangentFrame j) =
      toricRationalRegularBasis K i j := by
  letI := C.ground
  letI : Algebra C.ring (F K) := (C.functionFieldMap K).toAlgebra
  letI : IsScalarTower K C.ring (F K) :=
    IsScalarTower.of_algebraMap_eq (fun r => (C.functionFieldMap_constant K r).symm)
  letI := branchLogFaceAlgebra K (maximalFace i)
  letI := branchLogFaceScalarTower K (maximalFace i)
  letI := branchLogFaceIsFractionRing K (maximalFace i)
  rw [C.cotangentFrame_eq, KaehlerDifferential.map_D, toricRationalRegularBasis,
    fractionCotangentBasis_apply, maximalChartCotangentBasis_apply, KaehlerDifferential.map_D]
  apply congrArg (D K (F K))
  exact (C.functionFieldMap_poly K (MvPolynomial.X j)).trans (hBranchPolynomialFieldMap_X K i j)

end

end Uniruledness.AbelianCover
