import Uniruledness.AbelianCover.BranchAlgebraCoordinateChange
import Uniruledness.AbelianCover.NormalizationCharacterGenericChart
import Uniruledness.AbelianCover.NormalizationSpecChart

/-!
# Normal character models on affine spectrum presentations
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A normal character algebra on an affine spectrum presents the restriction
of the normalization, with the original affine immersion as base chart. -/
theorem branchNormalization_has_characterSpecChart_withGenericPoint (A : Type u) [CommRing A]
    (f : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion f] [Nonempty (Spec (CommRingCat.of A))]
    (s : Fin 4 → A) [IsIntegrallyClosed (BranchAlgebra s)]
    (χ : BranchAlgebra ((affineChartFunctionFieldMap f).hom ∘ s) ≃ₐ[X.functionField] L) :
    let U := f ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens)
    ∃ j : ((fieldNormalizationMap X L) ⁻¹ᵁ U).toScheme ≅ Spec (CommRingCat.of (BranchAlgebra s)),
      j.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (BranchAlgebra s))) ≫ f =
        (fieldNormalizationMap X L ∣_ U) ≫ U.ι ∧
      Spec.map (CommRingCat.ofHom (χ.toRingHom.comp (branchAlgebraMap (affineChartFunctionFieldMap f).hom s))) ≫
        j.inv ≫ ((fieldNormalizationMap X L) ⁻¹ᵁ U).ι = extensionToNormalization X L := by
  let U := f ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens)
  have hU : IsAffineOpen U := by
    rw [show U = f.opensRange from f.image_top_eq_opensRange]
    exact isAffineOpen_opensRange f
  letI : Nonempty U := by
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of A)) := inferInstance
    exact ⟨⟨f x, ⟨x, trivial, rfl⟩⟩⟩
  let E := affineChartCoordinates f
  let e := E.commRingCatIsoToRingEquiv
  let t := e ∘ s
  let eC := branchAlgebraMapRingEquiv e s
  letI : IsIntegrallyClosed (BranchAlgebra t) := IsIntegrallyClosed.of_equiv eC
  let χ' : BranchAlgebra (algebraMap Γ(X, U) X.functionField ∘ t) ≃ₐ[X.functionField] L := χ
  let j := branchNormalizationChartIso X L U hU t χ'
  let j' := Scheme.Spec.mapIso eC.toCommRingCatIso.op
  let g := CommRingCat.ofHom (algebraMap Γ(X, U) (BranchAlgebra t))
  let p := CommRingCat.ofHom (algebraMap A (BranchAlgebra s))
  have h : p ≫ eC.toCommRingCatIso.hom = E.hom ≫ g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact branchAlgebraMapRingEquiv_algebraMap e s a
  refine ⟨j ≪≫ j', ?_, ?_⟩
  · change (j.hom ≫ Spec.map eC.toCommRingCatIso.hom) ≫ Spec.map p ≫ f = _
    calc
      _ = j.hom ≫ Spec.map (p ≫ eC.toCommRingCatIso.hom) ≫ f := by
        simp only [Spec.map_comp, Category.assoc]
      _ = (j.hom ≫ Spec.map g) ≫ hU.fromSpec := by
        simp only [h, Spec.map_comp, Category.assoc, E, affineChartCoordinates_fromSpec f hU]
      _ = _ := by
        rw [show j.hom ≫ Spec.map g = _ from branchNormalizationChartIso_comp X L U hU t χ',
          Category.assoc, hU.isoSpec_hom_fromSpec]
  · let r := CommRingCat.ofHom (χ.toRingHom.comp (branchAlgebraMap (affineChartFunctionFieldMap f).hom s))
    let q := CommRingCat.ofHom (branchAlgebraToField t χ')
    have hQ : eC.toCommRingCatIso.hom ≫ q = r := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      change χ' (branchAlgebraMap (algebraMap Γ(X, U) X.functionField) t
        (branchAlgebraMap e.toRingHom s z)) = χ (branchAlgebraMap (affineChartFunctionFieldMap f).hom s z)
      have hZ : branchAlgebraMap (algebraMap Γ(X, U) X.functionField) t
          (branchAlgebraMap e.toRingHom s z) = branchAlgebraMap (affineChartFunctionFieldMap f).hom s z := by
        apply (branchAlgebraCoordinates _).injective
        ext c
        have h₁ := branchAlgebraMap_coordinate e.toRingHom s z c
        have h₂ := branchAlgebraMap_coordinate (algebraMap Γ(X, U) X.functionField) t
          (branchAlgebraMap e.toRingHom s z) c
        have h₃ := branchAlgebraMap_coordinate (affineChartFunctionFieldMap f).hom s z c
        exact h₂.trans ((congrArg (algebraMap Γ(X, U) X.functionField) h₁).trans h₃.symm)
      exact congrArg χ hZ
    have hR : eC.toCommRingCatIso.inv ≫ r = q := by
      rw [← hQ, Iso.inv_hom_id_assoc]
    change Spec.map r ≫ (Spec.map eC.toCommRingCatIso.inv ≫ j.inv) ≫ _ = _
    simp only [Category.assoc]
    rw [← Spec.map_comp_assoc, hR]
    exact branchNormalizationChartIso_genericPoint X L U hU t χ'

/-- A normal character algebra on an affine spectrum presents the
restriction of the normalization over the original affine immersion. -/
theorem branchNormalization_has_characterSpecChart (A : Type u) [CommRing A]
    (f : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion f] [Nonempty (Spec (CommRingCat.of A))]
    (s : Fin 4 → A) [IsIntegrallyClosed (BranchAlgebra s)]
    (χ : BranchAlgebra ((affineChartFunctionFieldMap f).hom ∘ s) ≃ₐ[X.functionField] L) :
    let U := f ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens)
    ∃ j : ((fieldNormalizationMap X L) ⁻¹ᵁ U).toScheme ≅ Spec (CommRingCat.of (BranchAlgebra s)),
      j.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (BranchAlgebra s))) ≫ f =
        (fieldNormalizationMap X L ∣_ U) ≫ U.ι := by
  obtain ⟨j, hj, _⟩ := branchNormalization_has_characterSpecChart_withGenericPoint X L A f s χ
  exact ⟨j, hj⟩

end Uniruledness.AbelianCover
