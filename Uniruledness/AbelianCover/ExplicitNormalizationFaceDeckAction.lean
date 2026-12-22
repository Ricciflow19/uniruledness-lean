import Uniruledness.AbelianCover.ExplicitComplexKummerCover
import Uniruledness.AbelianCover.ExplicitKummerGenericDeckAction
import Uniruledness.AbelianCover.ExplicitNormalizationFaceRestriction
import Uniruledness.AbelianCover.NormalizationSectionDeck

/-!
# The deck action in actual affine character coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA
open scoped BigOperators

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance faceDeckBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance faceDeckFaceImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

local instance faceDeckMaximalImmersion (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i

local instance faceDeckFaceNonempty (s : FanFace) : Nonempty (toricFaceOpen K s) := by
  letI : IsIntegral (faceScheme K s.val) := faceScheme_isIntegral K s.val
  obtain ⟨x⟩ : Nonempty (faceScheme K s.val) := inferInstance
  exact ⟨⟨toricFaceInclusion K s x, ⟨x, trivial, rfl⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The embedding of a toric face ring into the function field agrees
with the chosen embedding on ground-field constants. -/
theorem hBranchFaceFunctionFieldMap_constant (s : FanFace) (c : K) :
    (affineChartFunctionFieldMap (toricFaceInclusion K s)).hom (algebraMap K (ChartRing K s.val) c) =
      hBranchGroundFieldMap K c := by
  let u : FanFace := ⟨∅, ⟨0, Finset.empty_subset _⟩⟩
  let h : u.val ⊆ s.val := Finset.empty_subset _
  let h₀ : u.val ⊆ chartFacets 0 := Finset.empty_subset _
  let p := CommRingCat.ofHom (maximalChartRingEquiv K 0).toRingHom
  let e := Scheme.Spec.mapIso (maximalChartRingEquiv K 0).toRingEquiv.toCommRingCatIso.op
  letI : IsOpenImmersion (Spec.map p) := inferInstanceAs (IsOpenImmersion e.hom)
  have hS := DFunLike.congr_fun (affineFaceFunctionFieldMap_restriction K u s h)
    (algebraMap K (ChartRing K s.val) c)
  have hBase := DFunLike.congr_fun (hBranchFaceFunctionFieldMap K 0 u h₀)
    (algebraMap K (ChartRing K (chartFacets 0)) c)
  have hPoly := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (affineChartFunctionFieldMap_restrict (maximalChartInclusion K 0) p (hBranchPolynomialChart K 0) rfl))
    (algebraMap K (ChartRing K (chartFacets 0)) c)
  change (affineChartFunctionFieldMap (toricFaceInclusion K u)).hom
      ((restrictChartRing K h) (algebraMap K (ChartRing K s.val) c)) = _ at hS
  change (affineChartFunctionFieldMap (toricFaceInclusion K u)).hom
      ((restrictChartRing K h₀) (algebraMap K (ChartRing K (chartFacets 0)) c)) = _ at hBase
  rw [(restrictChartRing K h).commutes] at hS
  rw [(restrictChartRing K h₀).commutes] at hBase
  change (affineChartFunctionFieldMap (hBranchPolynomialChart K 0)).hom
      (maximalChartRingEquiv K 0 (algebraMap K (ChartRing K (chartFacets 0)) c)) = _ at hPoly
  rw [(maximalChartRingEquiv K 0).commutes] at hPoly
  exact hS.symm.trans (hBase.trans hPoly.symm)

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
/-- On each actual affine normalization section ring, the deck action
multiplies a branch basis section by the ground-field character value. -/
theorem normalizationFaceSectionDeck_basis (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (g a : CoverCharacter) (r : ChartRing K s.val) :
    let X := toricScheme K
    let L := KummerField (hBranchRatio K)
    let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
    let σ := ((hBranchKummerGaloisEquiv K hζ).symm g).toMul
    let b := restrictChartRing K hi ∘ hBranchChartSections K i
    let E := normalizationFaceSectionEquiv K i s hi hζ
    E (normalizationSectionDeck X L σ (toricFaceOpen K s) (E.symm (branchBasis b a r))) =
      branchBasis b a (algebraMap K (ChartRing K s.val) (ξ ^ (∑ j : Fin 3, a j * g j).val) * r) := by
  let X := toricScheme K
  let F := X.functionField
  let L := KummerField (hBranchRatio K)
  let ζ := hBranchGroundFieldMap K ξ
  let hζ : IsPrimitiveRoot ζ 3 := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  let σ := ((hBranchKummerGaloisEquiv K hζ).symm g).toMul
  let b := restrictChartRing K hi ∘ hBranchChartSections K i
  let α := (affineChartFunctionFieldMap (toricFaceInclusion K s)).hom
  let E := normalizationFaceSectionEquiv K i s hi hζ
  let χ := hBranchGenericFiberEquiv K i hζ
  let x := E.symm (branchBasis b a r)
  let y := normalizationSectionDeck X L σ (toricFaceOpen K s) x
  let n := (∑ j : Fin 3, a j * g j).val
  let c := algebraMap K (ChartRing K s.val) (ξ ^ n)
  have hAffine : IsAffineOpen (toricFaceOpen K s) := by
    rw [toricFaceOpen, Scheme.Hom.image_top_eq_opensRange]
    letI : IsAffine (faceScheme K s.val) :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of (ChartRing K s.val))))
    exact isAffineOpen_opensRange (toricFaceInclusion K s)
  have hDeck : normalizationSectionsToField X L (toricFaceOpen K s) y =
      σ (normalizationSectionsToField X L (toricFaceOpen K s) x) :=
    congrArg (fun m => m x) (normalizationSectionsToField_deck X L σ _ hAffine)
  have hConst : α c = ζ ^ n := by
    change α (algebraMap K (ChartRing K s.val) (ξ ^ n)) = ζ ^ n
    rw [hBranchFaceFunctionFieldMap_constant K s, map_pow]
  have hBasis :
      χ (branchAlgebraMap α b (branchBasis b a (c * r))) =
        algebraMap F L (ζ ^ n) * χ (branchAlgebraMap α b (branchBasis b a r)) := by
    rw [branchAlgebraMap_basis, branchAlgebraMap_basis, map_mul, hConst]
    have hMul : branchBasis (α ∘ b) a (ζ ^ n * α r) =
        ζ ^ n • branchBasis (hBranchFunctionFieldValue K i) a (α r) := by
      apply (branchAlgebraCoordinates (hBranchFunctionFieldValue K i)).injective
      rw [map_smul]
      change Finsupp.single a (ζ ^ n * α r) = ζ ^ n • (Finsupp.single a (α r) : CoverCharacter →₀ F)
      rw [Finsupp.smul_single, smul_eq_mul]
    rw [hMul]
    change χ.toLinearEquiv (ζ ^ n • branchBasis (hBranchFunctionFieldValue K i) a (α r)) =
      algebraMap F L (ζ ^ n) * χ.toLinearEquiv (branchBasis (hBranchFunctionFieldValue K i) a (α r))
    exact (χ.toLinearEquiv.map_smul (ζ ^ n) (branchBasis (hBranchFunctionFieldValue K i) a (α r))).trans
      (Algebra.smul_def _ _)
  change E y = branchBasis b a (c * r)
  apply branchAlgebraMap_injective α b (affineChartFunctionFieldMap_injective (toricFaceInclusion K s))
  apply χ.injective
  calc
    _ = normalizationSectionsToField X L (toricFaceOpen K s) y :=
      normalizationFaceSectionEquiv_toField K i s hi hζ y
    _ = σ (normalizationSectionsToField X L (toricFaceOpen K s) x) := hDeck
    _ = σ (χ (branchAlgebraMap α b (branchBasis b a r))) := by
      rw [← normalizationFaceSectionEquiv_toField K i s hi hζ x, E.apply_symm_apply]
    _ = algebraMap F L (ζ ^ n) * χ (branchAlgebraMap α b (branchBasis b a r)) := by
      rw [branchAlgebraMap_basis]
      exact hBranchGenericFiberEquiv_deck_basis K i hζ g a (α r)
    _ = _ := hBasis.symm

end Uniruledness.AbelianCover
