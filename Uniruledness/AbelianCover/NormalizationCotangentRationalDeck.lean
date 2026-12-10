import Uniruledness.AbelianCover.NormalizationCotangentRationalMap

/-!
# Equivariance of the rational map for actual normalization differentials
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K]
variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]
variable (f : X ⟶ Spec (CommRingCat.of K))

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Deck automorphisms of the extension field fix its actual ground
map from the structure morphism of the normalization. -/
theorem normalizationFieldGroundHom_deck (σ : L ≃ₐ[X.functionField] L)
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    normalizationFieldGroundHom K X L f ≫ CommRingCat.ofHom σ.toRingHom =
      normalizationFieldGroundHom K X L f := by
  let n := fieldNormalizationMap X L
  let g := schemeSectionsGroundHom K (n ≫ f) (n ⁻¹ᵁ U)
  let p := normalizationSectionsToField X L U
  let D := normalizationSectionDeck X L σ U
  have hg : g ≫ p = normalizationFieldGroundHom K X L f :=
    normalizationSectionsToField_ground K X L f U
  have hd : D ≫ p = p ≫ CommRingCat.ofHom σ.toRingHom :=
    normalizationSectionsToField_deck X L σ U hU
  have hD : g ≫ D = g := normalizationSectionDeck_ground K X L f σ U
  rw [← hg, Category.assoc, ← hd, ← Category.assoc, hD]

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationFieldDeck_commutes_ground (σ : L ≃ₐ[X.functionField] L)
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) (t : K) :
    σ.toRingHom ((normalizationFieldGroundHom K X L f).hom t) =
      (normalizationFieldGroundHom K X L f).hom t := by
  let p := (normalizationFieldGroundHom K X L f).hom
  have hp : σ.toRingHom.comp p = p :=
    CommRingCat.hom_ext_iff.mp (normalizationFieldGroundHom_deck K X L f σ U hU)
  exact RingHom.congr_fun hp t

set_option maxHeartbeats 7800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The field deck operator considered as an endomorphism over the
ground ring of the normalization. -/
def normalizationFieldDeckAlgHom (σ : L ≃ₐ[X.functionField] L)
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    letI := normalizationFieldGroundAlgebra K X L f
    L →ₐ[K] L := by
  letI := normalizationFieldGroundAlgebra K X L f
  exact
    { toRingHom := σ.toRingHom
      commutes' := normalizationFieldDeck_commutes_ground K X L f σ U hU }

set_option maxHeartbeats 5900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Passing from normalization section differentials to rational
differentials intertwines the actual section deck operator and the field deck operator. -/
theorem normalizationCotangentRationalMap_deck (σ : L ≃ₐ[X.functionField] L)
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (x : (normalizationSectionsOverBase K X L f ⋙ cotangentModuleFunctor K).obj (op U)) :
    letI := normalizationFieldGroundAlgebra K X L f
    normalizationCotangentRationalMap K X L f U ((normalizationCotangentOverBaseDeck K X L f σ).app (op U) x) =
      cotangentOfAlgHom (normalizationFieldDeckAlgHom K X L f σ U hU)
        (normalizationCotangentRationalMap K X L f U x) := by
  letI := normalizationFieldGroundAlgebra K X L f
  let p := normalizationSectionFieldAlgHom K X L f U
  let D := ((normalizationSectionsOverBaseDeck K X L f σ).app (op U)).hom
  let d := normalizationFieldDeckAlgHom K X L f σ U hU
  have h : p.comp D = d.comp p := by
    apply AlgHom.ext
    intro r
    change normalizationSectionsToField X L U (normalizationSectionDeck X L σ U r) =
      σ (normalizationSectionsToField X L U r)
    exact ConcreteCategory.congr_hom (normalizationSectionsToField_deck X L σ U hU) r
  change cotangentOfAlgHom p (cotangentOfAlgHom D x) = cotangentOfAlgHom d (cotangentOfAlgHom p x)
  rw [← LinearMap.comp_apply, ← cotangentOfAlgHom_comp, h, cotangentOfAlgHom_comp] <;> rfl

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a smooth affine normalization open, a regular form satisfies
the weight equation exactly when its rational image does. -/
theorem normalizationCotangentRationalMap_eigen_iff [FiniteDimensional X.functionField L]
    [Smooth (fieldNormalizationMap X L ≫ f)] (σ : L ≃ₐ[X.functionField] L)
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) (w : K)
    (x : (normalizationSectionsOverBase K X L f ⋙ cotangentModuleFunctor K).obj (op U)) :
    letI := normalizationFieldGroundAlgebra K X L f
    ((normalizationCotangentOverBaseDeck K X L f σ).app (op U) x = w • x) ↔
      cotangentOfAlgHom (normalizationFieldDeckAlgHom K X L f σ U hU)
        (normalizationCotangentRationalMap K X L f U x) = w • normalizationCotangentRationalMap K X L f U x := by
  letI := normalizationFieldGroundAlgebra K X L f
  rw [← normalizationCotangentRationalMap_deck K X L f σ U hU x,
    ← (normalizationCotangentRationalMap K X L f U).map_smul]
  exact (normalizationCotangentRationalMap_injective K X L f U hU).eq_iff.symm

end

end Uniruledness.AbelianCover
