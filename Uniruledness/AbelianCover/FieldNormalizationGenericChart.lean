import Uniruledness.AbelianCover.FieldNormalizationFinite

/-!
# The common generic point in affine normalization models
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

variable (X : Scheme.{u}) [IsIntegral X]
variable (L : Type u) [Field L] [Algebra X.functionField L]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The generic point of the field normalization, written in an affine
model, is exactly the inclusion of the model ring in the extension field. -/
theorem fieldNormalizationAffineChartIso_genericPoint (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (C : Type u) [CommRing C] [IsDomain C] [Algebra Γ(X, U) C] [Algebra C L]
    [Module.Finite Γ(X, U) C] [IsIntegrallyClosed C] [IsFractionRing C L] :
    letI := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
    ∀ h : IsScalarTower Γ(X, U) C L,
      Spec.map (CommRingCat.ofHom (algebraMap C L)) ≫
        (fieldNormalizationAffineChartIso X L U hU C h).inv ≫
        ((fieldNormalizationMap X L) ⁻¹ᵁ U).ι = extensionToNormalization X L := by
  intro h
  let n := fieldNormalizationMap X L
  let V := n ⁻¹ᵁ U
  let hV := hU.preimage n
  letI : Algebra Γ(X, U) Γ(fieldNormalization X L, V) := (n.app U).hom.toAlgebra
  let e := fieldNormalizationAffineAlgebraEquiv X L U hU C h
  have he : CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom (algebraMap C L) =
      normalizationSectionsToField X L U := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (fieldNormalizationAffineAlgebraEquiv_toField X L U hU C h)
  change Spec.map (CommRingCat.ofHom (algebraMap C L)) ≫
    (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ hV.isoSpec.inv) ≫ V.ι = _
  simp only [Category.assoc, IsAffineOpen.isoSpec_inv_ι]
  rw [← Spec.map_comp_assoc, he]
  exact (extensionToNormalization_eq_specMap X L U hU).symm

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The specified extension field gives a dominant point of the actual
normalization. This can be checked in any nonempty affine chart of the base. -/
theorem extensionToNormalization_isDominant_of_affine [FiniteDimensional X.functionField L]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] : IsDominant (extensionToNormalization X L) := by
  let N := fieldNormalization X L
  let n := fieldNormalizationMap X L
  let V := n ⁻¹ᵁ U
  let hV := hU.preimage n
  letI : IsIntegral N := fieldNormalization_isIntegral X L
  letI : Nonempty V := fieldNormalization_preimage_nonempty X L U
  letI : IsDominant V.ι := Opens.isDominant_ι (V.isOpen.dense (by
    obtain ⟨x⟩ : Nonempty V := inferInstance
    exact ⟨x.val, x.property⟩))
  letI : IsDominant hV.fromSpec := by
    rw [← hV.isoSpec_inv_ι]
    infer_instance
  let R := Γ(N, V)
  let m := normalizationSectionsToField X L U
  letI : Algebra R L := m.hom.toAlgebra
  letI : IsFractionRing R L := normalizationSectionsToField_isFractionRing X L U hU
  letI : IsDominant (Spec.map m) := by
    constructor
    change DenseRange (PrimeSpectrum.comap m.hom)
    have hm : Function.Injective m.hom := IsFractionRing.injective R L
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot _).mp hm]
    exact bot_le
  rw [extensionToNormalization_eq_specMap X L U hU]
  exact inferInstanceAs (IsDominant (Spec.map m ≫ hV.fromSpec))

end

end Uniruledness.AbelianCover
