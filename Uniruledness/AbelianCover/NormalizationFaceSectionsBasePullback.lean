import Uniruledness.AbelianCover.ExplicitNormalizationFaceRestriction
import Uniruledness.AbelianCover.NormalizationCotangentPullbackGeneric

/-!
# The actual pullback of base coordinates into a branch algebra
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance faceBasePullbackIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField
private abbrev L := KummerField (hBranchRatio K)
private abbrev p := fieldNormalizationMap (X K) (L K)

local instance faceBasePullbackImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

local instance faceBasePullbackSpecNonempty (s : FanFace) : Nonempty (faceScheme K s.val) := by
  letI : IsIntegral (faceScheme K s.val) := faceScheme_isIntegral K s.val
  infer_instance

local instance faceBasePullbackNonempty (s : FanFace) : Nonempty (toricFaceOpen K s) := by
  obtain ⟨x⟩ : Nonempty (faceScheme K s.val) := inferInstance
  exact ⟨⟨toricFaceInclusion K s x, ⟨x, trivial, rfl⟩⟩⟩

variable [CharZero (F K)]

set_option maxHeartbeats 5400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine branch coordinates carry the pullback on actual
section rings to the inclusion of the base into the branch algebra. -/
theorem normalizationFaceSectionEquiv_pullback (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) (r : ChartRing K s.val) :
    let b := restrictChartRing K hi ∘ hBranchChartSections K i
    normalizationFaceSectionEquiv K i s hi hζ
      ((p K).app (toricFaceOpen K s) ((affineChartCoordinates (toricFaceInclusion K s)).hom r)) =
      algebraMap (ChartRing K s.val) (BranchAlgebra b) r := by
  let U := toricFaceOpen K s
  let b := restrictChartRing K hi ∘ hBranchChartSections K i
  let α := (affineChartFunctionFieldMap (toricFaceInclusion K s)).hom
  let χ := hBranchGenericFiberEquiv K i hζ
  let E := normalizationFaceSectionEquiv K i s hi hζ
  let x := (affineChartCoordinates (toricFaceInclusion K s)).hom r
  apply branchAlgebraMap_injective α b (affineChartFunctionFieldMap_injective (toricFaceInclusion K s))
  apply χ.injective
  calc
    χ (branchAlgebraMap α b (E ((p K).app U x))) =
        normalizationSectionsToField (X K) (L K) U ((p K).app U x) :=
      normalizationFaceSectionEquiv_toField K i s hi hζ _
    _ = algebraMap (F K) (L K) (α r) := by
      have he := normalizationSectionPullback_toField (X K) (L K) U
      rw [Scheme.Hom.appLE_eq_app (p K)] at he
      exact ConcreteCategory.congr_hom he x
    _ = χ (branchAlgebraMap α b (algebraMap (ChartRing K s.val) (BranchAlgebra b) r)) := by
      change _ = χ (branchAlgebraMap α b (branchBasis b 0 r))
      rw [branchAlgebraMap_basis]
      exact (χ.commutes (α r)).symm

end

end Uniruledness.AbelianCover
