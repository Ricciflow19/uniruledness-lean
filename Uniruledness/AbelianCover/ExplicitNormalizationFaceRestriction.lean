import Uniruledness.AbelianCover.ExplicitToricNormalizationFaceSections
import Uniruledness.AbelianCover.ExplicitBranchCommonFaceTransition
import Uniruledness.AbelianCover.NormalizationSectionRestriction
import Uniruledness.AbelianCover.ToricFaceSectionCoordinates

/-!
# Naturality of the normalization's section coordinates in a fixed frame
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationRestrictionBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance normalizationRestrictionFaceImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

local instance normalizationRestrictionFaceNonempty (s : FanFace) : Nonempty (toricFaceOpen K s) := by
  letI : IsIntegral (faceScheme K s.val) := faceScheme_isIntegral K s.val
  obtain ⟨x⟩ : Nonempty (faceScheme K s.val) := inferInstance
  exact ⟨⟨toricFaceInclusion K s x, ⟨x, trivial, rfl⟩⟩⟩

variable [CharZero (toricScheme K).functionField]

/-- The section coordinates of a face inherited from a containing chart. -/
noncomputable def normalizationFaceSectionEquiv (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    Γ(toricKummerCover K (hBranchRatio K),
        (toricKummerCoverMap K (hBranchRatio K)) ⁻¹ᵁ toricFaceOpen K s) ≃+*
      BranchAlgebra (restrictChartRing K hi ∘ hBranchChartSections K i) :=
  (hBranchNormalization_has_faceSections K i s hi hζ).choose

set_option backward.isDefEq.respectTransparency false in
theorem normalizationFaceSectionEquiv_toField (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    (x : Γ(toricKummerCover K (hBranchRatio K),
      (toricKummerCoverMap K (hBranchRatio K)) ⁻¹ᵁ toricFaceOpen K s)) :
    hBranchGenericFiberEquiv K i hζ
        (branchAlgebraMap (affineChartFunctionFieldMap (toricFaceInclusion K s)).hom _
          (normalizationFaceSectionEquiv K i s hi hζ x)) =
      normalizationSectionsToField (toricScheme K) (KummerField (hBranchRatio K)) (toricFaceOpen K s) x :=
  (hBranchNormalization_has_faceSections K i s hi hζ).choose_spec x

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Within a fixed chart frame, actual normalization sections restrict
coefficientwise to smaller affine faces. -/
theorem normalizationFaceSectionEquiv_restrict (i : MaximalChart) (s t : FanFace)
    (h : s.val ⊆ t.val) (ht : t.val ⊆ chartFacets i) (hOpen : toricFaceOpen K s ≤ toricFaceOpen K t)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    (x : Γ(toricKummerCover K (hBranchRatio K),
      (toricKummerCoverMap K (hBranchRatio K)) ⁻¹ᵁ toricFaceOpen K t)) :
    let N := toricKummerCover K (hBranchRatio K)
    let f := toricKummerCoverMap K (hBranchRatio K)
    normalizationFaceSectionEquiv K i s (h.trans ht) hζ
        (N.presheaf.map (homOfLE (f.preimage_mono hOpen)).op x) =
      branchAlgebraMap (restrictChartRing K h).toRingHom (restrictChartRing K ht ∘ hBranchChartSections K i)
        (normalizationFaceSectionEquiv K i t ht hζ x) := by
  let N := toricKummerCover K (hBranchRatio K)
  let f := toricKummerCoverMap K (hBranchRatio K)
  let X := toricScheme K
  let L := KummerField (hBranchRatio K)
  let χ := hBranchGenericFiberEquiv K i hζ
  let α := (affineChartFunctionFieldMap (toricFaceInclusion K s)).hom
  let β := (affineChartFunctionFieldMap (toricFaceInclusion K t)).hom
  let p := (restrictChartRing K h).toRingHom
  let b := restrictChartRing K ht ∘ hBranchChartSections K i
  let c := restrictChartRing K (h.trans ht) ∘ hBranchChartSections K i
  let y := N.presheaf.map (homOfLE (f.preimage_mono hOpen)).op x
  let z := normalizationFaceSectionEquiv K i t ht hζ x
  apply branchAlgebraMap_injective α c (affineChartFunctionFieldMap_injective (toricFaceInclusion K s))
  apply χ.injective
  change χ (branchAlgebraMap α c (normalizationFaceSectionEquiv K i s (h.trans ht) hζ y)) =
    χ (branchAlgebraMap α (p ∘ b) (branchAlgebraMap p b z))
  calc
    _ = normalizationSectionsToField X L (toricFaceOpen K s) y :=
      normalizationFaceSectionEquiv_toField K i s (h.trans ht) hζ y
    _ = normalizationSectionsToField X L (toricFaceOpen K t) x :=
      congrArg (fun g => g x) (normalizationSectionsToField_restrict X L _ _ hOpen)
    _ = χ (branchAlgebraMap β b z) := (normalizationFaceSectionEquiv_toField K i t ht hζ x).symm
    _ = _ := by
      rw [branchAlgebraMap_comp_apply p α b,
        show α.comp p = β from affineFaceFunctionFieldMap_restriction K s t h]

end Uniruledness.AbelianCover
