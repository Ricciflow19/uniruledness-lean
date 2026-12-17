import Uniruledness.AbelianCover.NormalizationCotangentDeck
import Uniruledness.AbelianCover.SmoothCotangentFractionField

/-!
# Rational images of the actual affine normalization differentials
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K]
variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]
variable (f : X ⟶ Spec (CommRingCat.of K))

/-- The ground-ring map into the normalization's specified extension field. -/
def normalizationFieldGroundHom : CommRingCat.of K ⟶ CommRingCat.of L :=
  schemeSectionsGroundHom K (extensionGenericMap X L ≫ f) ⊤ ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom

abbrev normalizationFieldGroundAlgebra : Algebra K L :=
  (normalizationFieldGroundHom K X L f).hom.toAlgebra

private theorem normalizationRational_appLE_eq {Y Z : Scheme.{u}} {g g' : Y ⟶ Z} (h : g = g')
    (U : Z.Opens) (V : Y.Opens) (hg : V ≤ g ⁻¹ᵁ U) (hg' : V ≤ g' ⁻¹ᵁ U) :
    g.appLE U V hg = g'.appLE U V hg' := by
  subst g'
  rfl

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Generic evaluation carries the actual section-ring ground map to
the canonical ground map of the specified extension field. -/
theorem normalizationSectionsToField_ground (U : X.Opens) [Nonempty U] :
    schemeSectionsGroundHom K (fieldNormalizationMap X L ≫ f) ((fieldNormalizationMap X L) ⁻¹ᵁ U) ≫
      normalizationSectionsToField X L U = normalizationFieldGroundHom K X L f := by
  have hComp : extensionToNormalization X L ≫ (fieldNormalizationMap X L ≫ f) =
      extensionGenericMap X L ≫ f := by
    rw [← Category.assoc, extensionToNormalization_comp]
  simp only [normalizationFieldGroundHom, normalizationSectionsToField, schemeSectionsGroundHom,
    Category.assoc, Scheme.Hom.appLE_comp_appLE_assoc]
  rw [normalizationRational_appLE_eq hComp]

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
/-- View the section-to-field map as an algebra map over the given ground ring. -/
def normalizationSectionFieldAlgHom (U : X.Opens) [Nonempty U] :
    letI := normalizationFieldGroundAlgebra K X L f
    ((normalizationSectionsOverBase K X L f).obj (op U)) →ₐ[K] L := by
  letI := normalizationFieldGroundAlgebra K X L f
  exact
    { toRingHom := (normalizationSectionsToField X L U).hom
      commutes' t := by
        change normalizationSectionsToField X L U
          (schemeSectionsGroundHom K (fieldNormalizationMap X L ≫ f)
            ((fieldNormalizationMap X L) ⁻¹ᵁ U) t) = normalizationFieldGroundHom K X L f t
        exact ConcreteCategory.congr_hom (normalizationSectionsToField_ground K X L f U) t }

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Map actual affine section-ring Kähler differentials into the
cotangent module of the common extension field. -/
def normalizationCotangentRationalMap (U : X.Opens) [Nonempty U] :
    letI := normalizationFieldGroundAlgebra K X L f
    ((normalizationSectionsOverBase K X L f ⋙ cotangentModuleFunctor K).obj (op U)) →ₗ[K] Ω[L⁄K] :=
  letI := normalizationFieldGroundAlgebra K X L f
  cotangentOfAlgHom (normalizationSectionFieldAlgHom K X L f U)

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rational image is compatible with all restriction maps. -/
theorem normalizationCotangentRationalMap_restrict (U V : X.Opens) [Nonempty U] [Nonempty V] (h : V ≤ U)
    (x : (normalizationSectionsOverBase K X L f ⋙ cotangentModuleFunctor K).obj (op U)) :
    normalizationCotangentRationalMap K X L f V
      ((normalizationSectionsOverBase K X L f ⋙ cotangentModuleFunctor K).map (homOfLE h).op x) =
        normalizationCotangentRationalMap K X L f U x := by
  letI := normalizationFieldGroundAlgebra K X L f
  let P := normalizationSectionsOverBase K X L f
  let R := (P.map (homOfLE h).op).hom
  let φ := normalizationSectionFieldAlgHom K X L f U
  let ψ := normalizationSectionFieldAlgHom K X L f V
  have hφ : ψ.comp R = φ := by
    apply AlgHom.ext
    intro r
    change normalizationSectionsToField X L V
      ((fieldNormalization X L).presheaf.map (homOfLE ((fieldNormalizationMap X L).preimage_mono h)).op r) =
        normalizationSectionsToField X L U r
    exact ConcreteCategory.congr_hom (normalizationSectionsToField_restrict X L U V h) r
  change cotangentOfAlgHom ψ (cotangentOfAlgHom R x) = cotangentOfAlgHom φ x
  rw [← LinearMap.comp_apply, ← cotangentOfAlgHom_comp, hφ]

set_option maxHeartbeats 5100000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a nonempty affine base open, the actual normalization cotangent
module embeds in the rational differential module when the cover is smooth. -/
theorem normalizationCotangentRationalMap_injective [FiniteDimensional X.functionField L]
    [Smooth (fieldNormalizationMap X L ≫ f)] (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    Function.Injective (normalizationCotangentRationalMap K X L f U) := by
  let n := fieldNormalizationMap X L
  let V := n ⁻¹ᵁ U
  let A := (normalizationSectionsOverBase K X L f).obj (op U)
  letI : Nonempty V := by
    obtain ⟨u⟩ := (inferInstance : Nonempty U)
    obtain ⟨x, hx⟩ := fieldNormalizationMap_surjective X L u.val
    refine ⟨⟨x, ?_⟩⟩
    change fieldNormalizationMap X L x ∈ U
    rw [hx]
    exact u.property
  letI : IsDomain A := inferInstanceAs (IsDomain Γ(fieldNormalization X L, V))
  letI := normalizationFieldGroundAlgebra K X L f
  let φ := normalizationSectionFieldAlgHom K X L f U
  letI : Algebra A L := (normalizationSectionsToField X L U).hom.toAlgebra
  letI : IsScalarTower K A L := IsScalarTower.of_algebraMap_eq (fun t => (φ.commutes t).symm)
  letI : IsFractionRing A L := normalizationSectionsToField_isFractionRing X L U hU
  letI : Algebra.Smooth K A :=
    smoothSchemeAffineGroundSections K (n ≫ f) V (hU.preimage n)
  exact smoothCotangentFractionField_injective K A L

end

end Uniruledness.AbelianCover
