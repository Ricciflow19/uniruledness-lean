import Uniruledness.AbelianCover.ExplicitBranchCharacterTransitions
import Uniruledness.AbelianCover.ExplicitToricCharacterNormal
import Uniruledness.AbelianCover.NormalizationCharacterSpecChart

/-!
# The normalization in the original toric character charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance maximalChartImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each original toric chart has the normal ring of the explicit character
algebra, in the same frame used for its Cartier transition functions. -/
theorem hBranchChartSections_characterNormal (i : MaximalChart)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    IsIntegrallyClosed (BranchAlgebra (hBranchChartSections K i)) := by
  let e := branchAlgebraMapRingEquiv (maximalChartRingEquiv K i).toRingEquiv
    (hBranchChartSections K i)
  letI : IsIntegrallyClosed
      (BranchAlgebra ((maximalChartRingEquiv K i).toRingEquiv ∘ hBranchChartSections K i)) :=
    hBranchPolynomialChart_characterNormal K i hζ
  exact IsIntegrallyClosed.of_equiv e.symm

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual normalization restriction over each maximal chart is the
spectrum of its rank-27 character algebra. -/
theorem hBranchNormalization_has_characterChart (i : MaximalChart)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    let n := toricKummerCoverMap K (hBranchRatio K)
    let f := maximalChartInclusion K i
    letI : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion K i
    let U := f ''ᵁ (⊤ : (faceScheme K (chartFacets i)).Opens)
    ∃ j : (n ⁻¹ᵁ U).toScheme ≅ Spec (CommRingCat.of (BranchAlgebra (hBranchChartSections K i))),
      j.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (ChartRing K (chartFacets i)) (BranchAlgebra (hBranchChartSections K i)))) ≫ f =
      (n ∣_ U) ≫ U.ι := by
  letI : IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i
  letI : IsIntegrallyClosed (BranchAlgebra (hBranchChartSections K i)) :=
    hBranchChartSections_characterNormal K i hζ
  exact branchNormalization_has_characterSpecChart (toricScheme K) (KummerField (hBranchRatio K))
    (ChartRing K (chartFacets i)) (maximalChartInclusion K i) (hBranchChartSections K i)
    (hBranchGenericFiberEquiv K i hζ)

end Uniruledness.AbelianCover
