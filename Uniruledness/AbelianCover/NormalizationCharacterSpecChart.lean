import Uniruledness.AbelianCover.BranchAlgebraCoordinateChange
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
theorem branchNormalization_has_characterSpecChart (A : Type u) [CommRing A]
    (f : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion f] [Nonempty (Spec (CommRingCat.of A))]
    (s : Fin 4 → A) [IsIntegrallyClosed (BranchAlgebra s)]
    (χ : BranchAlgebra ((affineChartFunctionFieldMap f).hom ∘ s) ≃ₐ[X.functionField] L) :
    let U := f ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens)
    ∃ j : ((fieldNormalizationMap X L) ⁻¹ᵁ U).toScheme ≅ Spec (CommRingCat.of (BranchAlgebra s)),
      j.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (BranchAlgebra s))) ≫ f =
        (fieldNormalizationMap X L ∣_ U) ≫ U.ι := by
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
  refine ⟨j ≪≫ j', ?_⟩
  change (j.hom ≫ Spec.map eC.toCommRingCatIso.hom) ≫ Spec.map p ≫ f = _
  calc
    _ = j.hom ≫ Spec.map (p ≫ eC.toCommRingCatIso.hom) ≫ f := by
      simp only [Spec.map_comp, Category.assoc]
    _ = (j.hom ≫ Spec.map g) ≫ hU.fromSpec := by
      simp only [h, Spec.map_comp, Category.assoc, E, affineChartCoordinates_fromSpec f hU]
    _ = _ := by
      rw [show j.hom ≫ Spec.map g = _ from branchNormalizationChartIso_comp X L U hU t χ',
        Category.assoc, hU.isoSpec_hom_fromSpec]

end Uniruledness.AbelianCover
