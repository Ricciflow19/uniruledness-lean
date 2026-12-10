import Uniruledness.AbelianCover.NormalizationCharacterSpecChart

/-!
# The normal affine character model inside the normalization function field
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism of affine section rings with a normal character algebra
is compatible with evaluation in the fixed extension field. -/
theorem branchNormalization_has_characterSectionsEquiv (U : X.Opens) (hU : IsAffineOpen U)
    [Nonempty U] (s : Fin 4 → Γ(X, U)) [IsIntegrallyClosed (BranchAlgebra s)]
    (χ : BranchAlgebra (algebraMap Γ(X, U) X.functionField ∘ s) ≃ₐ[X.functionField] L) :
    ∃ e : Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U) ≃+* BranchAlgebra s,
      ∀ x, branchAlgebraToField s χ (e x) = normalizationSectionsToField X L U x := by
  let A := Γ(X, U)
  let F := X.functionField
  let C := BranchAlgebra s
  letI : IsFractionRing A F := functionField_isFractionRing_of_isAffineOpen X U hU
  letI : Algebra A L := ((algebraMap F L).comp (X.germToFunctionField U).hom).toAlgebra
  letI : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsDomain C := branchAlgebra_isDomain s χ
  letI : Algebra C L := (branchAlgebraToField s χ).toAlgebra
  letI : IsFractionRing C L := branchAlgebra_isFractionRing s χ
  letI : Module.Finite A C := branchAlgebra_moduleFinite s
  letI : Algebra A Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U) :=
    ((fieldNormalizationMap X L).app U).hom.toAlgebra
  let h := branchAlgebraToField_isScalarTower s χ
  let e := (fieldNormalizationAffineAlgebraEquiv X L U hU C h).toRingEquiv
  refine ⟨e, fun x => ?_⟩
  exact fieldNormalizationAffineAlgebraEquiv_toField X L U hU C h x

theorem branchAlgebraMap_comp_apply {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    (f : A →+* B) (g : B →+* D) (s : Fin 4 → A) (x : BranchAlgebra s) :
    branchAlgebraMap g (f ∘ s) (branchAlgebraMap f s x) = branchAlgebraMap (g.comp f) s x := by
  change Finsupp.mapRange g g.map_zero (Finsupp.mapRange f f.map_zero x) =
    Finsupp.mapRange (g.comp f) (g.comp f).map_zero x
  apply Finsupp.ext
  intro a
  let z : CoverCharacter →₀ A := x
  calc
    _ = g (Finsupp.mapRange f f.map_zero z a) := Finsupp.mapRange_apply
    _ = g (f (z a)) := congrArg g Finsupp.mapRange_apply
    _ = (g.comp f) (z a) := rfl
    _ = _ := Finsupp.mapRange_apply.symm

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A normal character model presented by an affine spectrum gives the actual
section algebra on its pullback and the same embedding in the fixed field. -/
theorem branchNormalization_has_characterSpecSectionsEquiv (A : Type u) [CommRing A]
    (f : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion f] [Nonempty (Spec (CommRingCat.of A))]
    (s : Fin 4 → A) [IsIntegrallyClosed (BranchAlgebra s)]
    (χ : BranchAlgebra ((affineChartFunctionFieldMap f).hom ∘ s) ≃ₐ[X.functionField] L) :
    let U := f ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens)
    letI : Nonempty U := by
      obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of A)) := inferInstance
      exact ⟨⟨f x, ⟨x, trivial, rfl⟩⟩⟩
    ∃ e : Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U) ≃+* BranchAlgebra s,
      ∀ x, χ (branchAlgebraMap (affineChartFunctionFieldMap f).hom s (e x)) =
        normalizationSectionsToField X L U x := by
  let U := f ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens)
  have hU : IsAffineOpen U := by
    rw [show U = f.opensRange from f.image_top_eq_opensRange]
    exact isAffineOpen_opensRange f
  letI : Nonempty U := by
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of A)) := inferInstance
    exact ⟨⟨f x, ⟨x, trivial, rfl⟩⟩⟩
  let β := (affineChartCoordinates f).commRingCatIsoToRingEquiv
  let e := branchAlgebraMapRingEquiv β s
  let t := β ∘ s
  letI : IsIntegrallyClosed (BranchAlgebra t) := IsIntegrallyClosed.of_equiv e
  let χ' : BranchAlgebra (algebraMap Γ(X, U) X.functionField ∘ t) ≃ₐ[X.functionField] L := χ
  obtain ⟨a, ha⟩ := branchNormalization_has_characterSectionsEquiv X L U hU t χ'
  refine ⟨a.trans e.symm, fun x => ?_⟩
  rw [← ha x]
  change χ (branchAlgebraMap (affineChartFunctionFieldMap f).hom s (e.symm (a x))) =
    χ' (branchAlgebraMap (algebraMap Γ(X, U) X.functionField) t (a x))
  calc
    _ = χ' (branchAlgebraMap (algebraMap Γ(X, U) X.functionField) t (e (e.symm (a x)))) :=
      congrArg χ' (branchAlgebraMap_comp_apply β.toRingHom
        (algebraMap Γ(X, U) X.functionField) s (e.symm (a x))).symm
    _ = _ := by rw [e.apply_symm_apply]

end Uniruledness.AbelianCover
