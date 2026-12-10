import Uniruledness.AbelianCover.NormalizationFieldGroundComparison
import Uniruledness.AbelianCover.ExplicitNormalizationFaceDeckAction
import Uniruledness.AbelianCover.CotangentAlgebraEquivalences
import Uniruledness.AbelianCover.BranchAlgebraGround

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

local instance faceCotangentImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

local instance faceCotangentNonempty (s : FanFace) : Nonempty (toricFaceOpen K s) := by
  letI : IsIntegral (faceScheme K s.val) := faceScheme_isIntegral K s.val
  obtain ⟨x⟩ : Nonempty (faceScheme K s.val) := inferInstance
  exact ⟨⟨toricFaceInclusion K s x, ⟨x, trivial, rfl⟩⟩⟩

local instance faceCotangentGroundAlgebra : Algebra K (L K) :=
  normalizationFieldGroundAlgebra K (toricScheme K) (L K) (f K)

attribute [local instance] branchAlgebraGround

variable [CharZero (F K)]

private abbrev faceBranch (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i) :=
  restrictChartRing K hi ∘ hBranchChartSections K i

private abbrev faceSections (s : FanFace) :=
  (normalizationSectionsOverBase K (toricScheme K) (L K) (f K)).obj (op (toricFaceOpen K s))

set_option maxHeartbeats 7200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationFaceGenericCoordinates (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    (x : BranchAlgebra (faceBranch K i s hi)) :
    normalizationSectionFieldAlgHom K (toricScheme K) (L K) (f K) (toricFaceOpen K s)
        ((normalizationFaceSectionEquiv K i s hi hζ).symm x) =
      hBranchGenericFiberEquiv K i hζ
        (branchAlgebraMap (affineChartFunctionFieldMap (toricFaceInclusion K s)).hom
          (faceBranch K i s hi) x) := by
  let e := normalizationFaceSectionEquiv K i s hi hζ
  have h := (normalizationFaceSectionEquiv_toField K i s hi hζ (e.symm x)).symm
  change _ = hBranchGenericFiberEquiv K i hζ
    (branchAlgebraMap (affineChartFunctionFieldMap (toricFaceInclusion K s)).hom
      (faceBranch K i s hi) (e (e.symm x))) at h
  rw [e.apply_symm_apply] at h
  exact h

set_option maxHeartbeats 7200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Generic evaluation of a branch-algebra face, as an algebra map over
the coefficient field of the normalization. -/
def normalizationFaceBranchAlgHom (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i)
    {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) : BranchAlgebra (faceBranch K i s hi) →ₐ[K] L K := by
  let a := (affineChartFunctionFieldMap (toricFaceInclusion K s)).hom
  let χ := hBranchGenericFiberEquiv K i hζ
  let b := faceBranch K i s hi
  let e : faceSections K s ≃+* BranchAlgebra b := normalizationFaceSectionEquiv K i s hi hζ
  let ψ := normalizationSectionFieldAlgHom K (toricScheme K) (L K) (f K) (toricFaceOpen K s)
  exact
    { toRingHom := ψ.toRingHom.comp e.symm.toRingHom
      commutes' c := by
        refine (normalizationFaceGenericCoordinates K i s hi hζ
          (algebraMap K (BranchAlgebra b) c)).trans ?_
        change χ (branchAlgebraMap a b (algebraMap (ChartRing K s.val) (BranchAlgebra b)
          (algebraMap K (ChartRing K s.val) c))) =
          (normalizationFieldGroundHom K (toricScheme K) (L K) (f K)).hom c
        rw [branchAlgebraMap_algebraMap]
        change χ (algebraMap (F K) (BranchAlgebra (hBranchFunctionFieldValue K i))
          (a (algebraMap K (ChartRing K s.val) c))) = _
        calc
          _ = algebraMap (F K) (L K) (a (algebraMap K (ChartRing K s.val) c)) := χ.commutes _
          _ = algebraMap (F K) (L K) (hBranchGroundFieldMap K c) :=
            congrArg (algebraMap (F K) (L K)) (hBranchFaceFunctionFieldMap_constant K s c)
          _ = _ := (RingHom.congr_fun (normalizationFieldGroundHom_explicitKummer K) c).symm }

set_option maxHeartbeats 6700000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationFaceBranchAlgHom_apply (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    (x : BranchAlgebra (faceBranch K i s hi)) :
    normalizationFaceBranchAlgHom K i s hi hζ x =
      hBranchGenericFiberEquiv K i hζ
        (branchAlgebraMap (affineChartFunctionFieldMap (toricFaceInclusion K s)).hom
          (faceBranch K i s hi) x) :=
  normalizationFaceGenericCoordinates K i s hi hζ x

set_option maxHeartbeats 7100000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationFaceBranchAlgHom_injective (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    Function.Injective (normalizationFaceBranchAlgHom K i s hi hζ) := by
  intro x y h
  rw [normalizationFaceBranchAlgHom_apply, normalizationFaceBranchAlgHom_apply] at h
  have e := (hBranchGenericFiberEquiv K i hζ).injective h
  exact branchAlgebraMap_injective _ _ (affineChartFunctionFieldMap_injective (toricFaceInclusion K s)) e

set_option maxHeartbeats 7200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The section-ring coordinates of a normalization face preserve the
actual ground algebra from its structure morphism. -/
def normalizationFaceSectionAlgEquiv (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i)
    {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    (normalizationSectionsOverBase K (toricScheme K) (L K) (f K)).obj (op (toricFaceOpen K s)) ≃ₐ[K]
      BranchAlgebra (faceBranch K i s hi) := by
  let e : faceSections K s ≃+* BranchAlgebra (faceBranch K i s hi) :=
    normalizationFaceSectionEquiv K i s hi hζ
  let φ := normalizationFaceBranchAlgHom K i s hi hζ
  let ψ := normalizationSectionFieldAlgHom K (toricScheme K) (L K) (f K) (toricFaceOpen K s)
  refine { __ := e, commutes' := fun c => ?_ }
  apply (normalizationFaceBranchAlgHom_injective K i s hi hζ)
  change φ (e (algebraMap K (faceSections K s) c)) = φ (algebraMap K _ c)
  rw [φ.commutes]
  change ψ (e.symm (e (algebraMap K (faceSections K s) c))) = _
  rw [e.symm_apply_apply, ψ.commutes]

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
    let e₀ : faceSections K s ≃+* BranchAlgebra (faceBranch K i s hi) :=
      normalizationFaceSectionEquiv K i s hi hζ
    change ψ (e₀.symm (e₀ r)) = ψ r
    rw [e₀.symm_apply_apply]
  change cotangentOfAlgHom φ (cotangentOfAlgHom e.toAlgHom x) = cotangentOfAlgHom ψ x
  rw [← LinearMap.comp_apply, ← cotangentOfAlgHom_comp, h]

end

end Uniruledness.AbelianCover
