import Uniruledness.AbelianCover.NormalizationFieldGroundComparison
import Uniruledness.AbelianCover.ExplicitNormalizationFaceDeckAction
import Uniruledness.AbelianCover.CotangentAlgebraEquivalences

/-!
# Ground-linear cotangent coordinates on the actual normalization faces
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance faceCotangentBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev F := (toricScheme K).functionField
private abbrev L := KummerField (hBranchRatio K)
private abbrev f := toricStructureMap K

local instance (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

local instance (s : FanFace) : Nonempty (toricFaceOpen K s) := by
  letI : IsIntegral (faceScheme K s.val) := faceScheme_isIntegral K s.val
  obtain ⟨x⟩ : Nonempty (faceScheme K s.val) := inferInstance
  exact ⟨⟨toricFaceInclusion K s x, ⟨x, trivial, rfl⟩⟩⟩

local instance : Algebra K (L K) :=
  normalizationFieldGroundAlgebra K (toricScheme K) (L K) (f K)

local instance (s : FanFace) (b : Fin 4 → ChartRing K s.val) :
    Algebra K (BranchAlgebra b) :=
  ((algebraMap (ChartRing K s.val) (BranchAlgebra b)).comp (algebraMap K (ChartRing K s.val))).toAlgebra

variable [CharZero (F K)]

private abbrev faceBranch (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i) :=
  restrictChartRing K hi ∘ hBranchChartSections K i

set_option maxHeartbeats 5500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Generic evaluation of a branch-algebra face, as an algebra map over
the coefficient field of the normalization. -/
def normalizationFaceBranchAlgHom (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i)
    {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) : BranchAlgebra (faceBranch K i s hi) →ₐ[K] L K := by
  let a := (affineChartFunctionFieldMap (toricFaceInclusion K s)).hom
  let χ := hBranchGenericFiberEquiv K i hζ
  let b := faceBranch K i s hi
  exact
    { toRingHom := χ.toRingHom.comp (branchAlgebraMap a b)
      commutes' c := by
        change χ (branchAlgebraMap a b (algebraMap (ChartRing K s.val) (BranchAlgebra b)
          (algebraMap K (ChartRing K s.val) c))) = (normalizationFieldGroundHom K (toricScheme K) (L K) (f K)).hom c
        rw [branchAlgebraMap_algebraMap, χ.commutes, hBranchFaceFunctionFieldMap_constant,
          normalizationFieldGroundHom_explicitKummer] <;> rfl }

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationFaceBranchAlgHom_injective (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    Function.Injective (normalizationFaceBranchAlgHom K i s hi hζ) :=
  (hBranchGenericFiberEquiv K i hζ).injective.comp
    (branchAlgebraMap_injective _ _ (affineChartFunctionFieldMap_injective (toricFaceInclusion K s)))

set_option maxHeartbeats 6100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The section-ring coordinates of a normalization face preserve the
actual ground algebra from its structure morphism. -/
def normalizationFaceSectionAlgEquiv (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i)
    {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    (normalizationSectionsOverBase K (toricScheme K) (L K) (f K)).obj (op (toricFaceOpen K s)) ≃ₐ[K]
      BranchAlgebra (faceBranch K i s hi) := by
  let e := normalizationFaceSectionEquiv K i s hi hζ
  let φ := normalizationFaceBranchAlgHom K i s hi hζ
  refine { __ := e, commutes' := fun c => ?_ }
  apply normalizationFaceBranchAlgHom_injective K i s hi hζ
  change φ (e _) = φ _
  rw [φ.commutes]
  have h := normalizationFaceSectionEquiv_toField K i s hi hζ
    (schemeSectionsGroundHom K (fieldNormalizationMap (toricScheme K) (L K) ≫ f K)
      ((fieldNormalizationMap (toricScheme K) (L K)) ⁻¹ᵁ toricFaceOpen K s) c)
  change φ (e _) = _ at h
  rw [h]
  exact ConcreteCategory.congr_hom
    (normalizationSectionsToField_ground K (toricScheme K) (L K) (f K) (toricFaceOpen K s)) c

set_option maxHeartbeats 6100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Writing a regular differential in its face coordinates and then
mapping into rational differentials agrees with the intrinsic map. -/
theorem normalizationFaceCotangentCoordinates_rational (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    (x : ((normalizationSectionsOverBase K (toricScheme K) (L K) (f K)) ⋙ cotangentModuleFunctor K).obj
      (op (toricFaceOpen K s))) :
    cotangentOfAlgHom (normalizationFaceBranchAlgHom K i s hi hζ)
      (cotangentOfAlgEquiv (normalizationFaceSectionAlgEquiv K i s hi hζ) x) =
    normalizationCotangentRationalMap K (toricScheme K) (L K) (f K) (toricFaceOpen K s) x := by
  let e := normalizationFaceSectionAlgEquiv K i s hi hζ
  let φ := normalizationFaceBranchAlgHom K i s hi hζ
  let ψ := normalizationSectionFieldAlgHom K (toricScheme K) (L K) (f K) (toricFaceOpen K s)
  have h : φ.comp e.toAlgHom = ψ := by
    apply AlgHom.ext
    intro r
    exact normalizationFaceSectionEquiv_toField K i s hi hζ r
  change cotangentOfAlgHom φ (cotangentOfAlgHom e.toAlgHom x) = cotangentOfAlgHom ψ x
  rw [← LinearMap.comp_apply, ← cotangentOfAlgHom_comp, h]

end

end Uniruledness.AbelianCover
