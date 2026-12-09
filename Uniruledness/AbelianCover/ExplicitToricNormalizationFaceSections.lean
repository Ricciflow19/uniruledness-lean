import Uniruledness.AbelianCover.ExplicitToricCharacterFaceNormal
import Uniruledness.AbelianCover.NormalizationCharacterSections

/-!
# Original normalization sections on any common toric face
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationFaceSectionsBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance normalizationFaceSectionsChartImmersion (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i

local instance normalizationFaceSectionsFaceImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

local instance normalizationFaceSectionsFaceIntegral (s : FanFace) : IsIntegral (faceScheme K s.val) :=
  faceScheme_isIntegral K s.val

set_option backward.isDefEq.respectTransparency false in
theorem hBranchFaceFunctionFieldMap (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i) :
    (affineChartFunctionFieldMap (toricFaceInclusion K s)).hom.comp (restrictChartRing K hi).toRingHom =
      (affineChartFunctionFieldMap (maximalChartInclusion K i)).hom := by
  let f := maximalChartInclusion K i
  let p := CommRingCat.ofHom (restrictChartRing K hi).toRingHom
  letI : IsOpenImmersion (Spec.map p) :=
    faceMap_isOpenImmersion K (Finset.Subset.rfl : chartFacets i ⊆ _) hi
  have h : Spec.map p ≫ f = toricFaceInclusion K s := faceMap_comp_maximalChartInclusion K s i hi
  exact congrArg CommRingCat.Hom.hom (affineChartFunctionFieldMap_restrict f p (toricFaceInclusion K s) h)

variable [CharZero (toricScheme K).functionField]

private theorem transportBranchFiber_apply {F L : Type*} [Field F] [Field L] [Algebra F L]
    {s t : Fin 4 → F} (h : s = t) (e : BranchAlgebra t ≃ₐ[F] L) (x : BranchAlgebra s) :
    (h.symm ▸ e : BranchAlgebra s ≃ₐ[F] L) x = e x := by
  cases h
  rfl

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Read normalization sections over a common face in the branch frame
of a specified containing chart, with the canonical evaluation in the field. -/
theorem hBranchNormalization_has_faceSections (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    let X := toricScheme K
    let L := KummerField (hBranchRatio K)
    let f := toricFaceInclusion K s
    let U := f ''ᵁ (⊤ : (faceScheme K s.val).Opens)
    letI : Nonempty U := by
      obtain ⟨x⟩ : Nonempty (faceScheme K s.val) := inferInstance
      exact ⟨⟨f x, ⟨x, trivial, rfl⟩⟩⟩
    let g := (restrictChartRing K hi).toRingHom
    let σ := hBranchChartSections K i
    let α := (affineChartFunctionFieldMap f).hom
    ∃ e : Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U) ≃+* BranchAlgebra (g ∘ σ),
      ∀ x, hBranchGenericFiberEquiv K i hζ (branchAlgebraMap α (g ∘ σ) (e x)) =
        normalizationSectionsToField X L U x := by
  let X := toricScheme K
  let L := KummerField (hBranchRatio K)
  let f := toricFaceInclusion K s
  let U := f ''ᵁ (⊤ : (faceScheme K s.val).Opens)
  letI : Nonempty U := by
    obtain ⟨x⟩ : Nonempty (faceScheme K s.val) := inferInstance
    exact ⟨⟨f x, ⟨x, trivial, rfl⟩⟩⟩
  let g := (restrictChartRing K hi).toRingHom
  let σ := hBranchChartSections K i
  let α := (affineChartFunctionFieldMap f).hom
  let β := (affineChartFunctionFieldMap (maximalChartInclusion K i)).hom
  let χ := hBranchGenericFiberEquiv K i hζ
  have hSections : α ∘ (g ∘ σ) = β ∘ σ := by
    funext b
    exact DFunLike.congr_fun (hBranchFaceFunctionFieldMap K i s hi) (σ b)
  let χ' : BranchAlgebra (α ∘ (g ∘ σ)) ≃ₐ[X.functionField] L := hSections.symm ▸ χ
  letI : IsIntegrallyClosed (BranchAlgebra (g ∘ σ)) := hBranchFace_characterNormal K i s hi hζ
  obtain ⟨e, he⟩ := branchNormalization_has_characterSpecSectionsEquiv X L (ChartRing K s.val) f (g ∘ σ) χ'
  refine ⟨e, fun x => ?_⟩
  exact (transportBranchFiber_apply hSections χ _).symm.trans (he x)

end Uniruledness.AbelianCover
