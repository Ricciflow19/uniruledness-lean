import Uniruledness.AbelianCover.HermitianKahlerLinePositivity
import Uniruledness.AbelianCover.NormalizationExceptionalKahlerCoordinate

/-!
# Representing ordinary Kähler classes by the analytic Chern coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Matrix Set Uniruledness.AppendixA
open scoped BigOperators ComplexOrder

noncomputable section

local instance kahlerRepresentationBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance kahlerRepresentationBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev G := ULift CoverCharacter

local instance kahlerRepresentationCharted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

private abbrev c (i : Z) := chartAt V i
private abbrev A := holomorphicAtlasDerivative c
private abbrev d (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart
private abbrev D (R : NormalizationExceptionalDivisorAtlas) := holomorphicAtlasDerivative (d R)

/-- A closed two-form associated with a positive Hermitian matrix in each chart represents a Kähler class. -/
theorem normalizationComplexPoints_kahlerClass_of_hermitian
    (H : Z → V → Matrix (Fin 3) (Fin 3) ℂ) (η : closedChartTwoForms c A)
    (hHPos : ∀ i x, x ∈ (c i).target → (H i x).PosDef)
    (hAssoc : ∀ i x, x ∈ (c i).target → ∀ j l : Fin 3, ∀ a b : ℂ,
      η.val i x ![Pi.single j a, Pi.single l b] = (star a * H i x j l * b).im) :
    (Submodule.Quotient.mk η : AtlasDeRhamTwo c A) ∈ kahlerChartClasses c A := by
  refine ⟨η, ?_, ?_, rfl⟩
  · intro i x hx u v
    exact hermitianCoordinateTwoForm_complexStructure_invariant (H i x) (η.val i x) (hAssoc i x hx) u v
  · intro i x hx
    exact hermitianCoordinateTwoForm_positiveOnComplexLines (H i x) (η.val i x) (hHPos i x hx) (hAssoc i x hx)

namespace NormalizationExceptionalDivisorAtlas

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In analytic dimension 29, an ordinary Kähler class admits the signed
curvature coordinates, with its first toric coefficient positive. -/
theorem exists_kahlerChernCoordinates_of_finrank (R : NormalizationExceptionalDivisorAtlas)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (d R i).source, toricKummerCoverMap ℂ (hBranchRatio ℂ) (normalizationComplexPointSupport q) ∉
        rayBoundarySet ℂ 0) ∨ Nonempty (NormalizationRayZeroFrameData R i))
    (hDim : Module.finrank ℝ (realOneOneChartClasses c A) = 29)
    {a : AtlasDeRhamTwo c A} (ha : a ∈ kahlerChartClasses c A) :
    let b := normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover a
    ∃ (x y z : ℝ) (u : G → ℝ), 0 < x ∧ (∑ g, u g = 0) ∧
      (-4 * Real.pi) • b = R.adaptedToricBackground x y z + ∑ g, u g • R.curvatureClass g := by
  let b := normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover a
  have hb : b ∈ kahlerChartClasses (d R) (D R) :=
    normalizationDeRhamEquiv_refinedAtlas_mem_kahler R.analyticChart R.cover ha
  have hb₁ : b ∈ realOneOneChartClasses (d R) (D R) :=
    kahlerChartClasses_subset_realOneOneChartClasses _ _ hb
  have hDimR : Module.finrank ℝ (realOneOneChartClasses (d R) (D R)) = 29 :=
    ((normalizationRealOneOneEquiv_refinedAtlas R.analyticChart R.cover).finrank_eq).symm.trans hDim
  obtain ⟨x, y, z, u, hSum, hClass⟩ :=
    R.exists_analyticChernCoordinates hAdapted hDimR
      ((realOneOneChartClasses (d R) (D R)).smul_mem (-4 * Real.pi) hb₁)
  exact ⟨x, y, z, u, R.firstToricCoordinate_pos_of_kahler hAdapted hb x y z u hSum hClass, hSum, hClass⟩

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
