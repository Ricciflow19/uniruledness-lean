import Uniruledness.AbelianCover.AffineNormalizationNorm
import Uniruledness.AbelianCover.NormalizationCotangentDeck
import Uniruledness.AbelianCover.ToricCartierChernCocycles

/-!
# The norm of actual transition units and its logarithmic differential
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite
open scoped BigOperators

noncomputable section

universe u

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]
variable [FiniteDimensional X.functionField L]

private abbrev p := fieldNormalizationMap X L
private abbrev B (U : X.Opens) := Γ(fieldNormalization X L, (p X L) ⁻¹ᵁ U)

variable (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] [IsIntegrallyClosed Γ(X, U)]

/-- The regular affine normalization norm is multiplicative, hence
takes regular transition units to regular units. -/
def affineNormalizationNormMonoidHom : B X L U →* Γ(X, U) where
  toFun := affineNormalizationNorm X L U hU
  map_one' := by
    apply X.germToFunctionField_injective U
    rw [affineNormalizationNorm_toField]
    simp
  map_mul' := affineNormalizationNorm_mul X L U hU

/-- The regular norm of a unit on the affine preimage. -/
def affineNormalizationNormUnit : (B X L U)ˣ →* (Γ(X, U))ˣ :=
  Units.map (affineNormalizationNormMonoidHom X L U hU)

/-- The norm of a regular unit commutes with restriction. -/
theorem affineNormalizationNormUnit_restrict (V : X.Opens) (hV : IsAffineOpen V)
    [Nonempty V] [IsIntegrallyClosed Γ(X, V)] (h : V ≤ U) (a : (B X L U)ˣ) :
    Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom
        (affineNormalizationNormUnit X L U hU a) =
      affineNormalizationNormUnit X L V hV
        (Units.map ((fieldNormalization X L).presheaf.map
          (homOfLE ((p X L).preimage_mono h)).op).hom.toMonoidHom a) := by
  apply Units.ext
  exact affineNormalizationNorm_restrict X L U hU V hV h (a : B X L U)

variable [IsGalois X.functionField L]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an actual affine normalization chart, the pullback of the
norm unit is the product of its deck translates. -/
theorem affineNormalizationNormUnit_pullback_eq_deck_product (a : (B X L U)ˣ) :
    Units.map ((p X L).app U).hom.toMonoidHom (affineNormalizationNormUnit X L U hU a) =
      ∏ σ : Gal(L/X.functionField), Units.map (normalizationSectionDeck X L σ U).hom.toMonoidHom a := by
  classical
  let b := normalizationSectionsToField X L U
  letI : Algebra (B X L U) L := b.hom.toAlgebra
  letI : IsFractionRing (B X L U) L := normalizationSectionsToField_isFractionRing X L U hU
  apply Units.ext
  apply IsFractionRing.injective (B X L U) L
  let g : (B X L U)ˣ →* L :=
    { toFun := fun z => b.hom (z : B X L U)
      map_one' := b.hom.map_one
      map_mul' z w := b.hom.map_mul (z : B X L U) (w : B X L U) }
  change b.hom ((p X L).app U (affineNormalizationNorm X L U hU a)) =
    g (∏ σ : Gal(L/X.functionField), Units.map (normalizationSectionDeck X L σ U).hom.toMonoidHom a)
  rw [map_prod g]
  have hP (z : Γ(X, U)) :
      b.hom ((p X L).app U z) = algebraMap X.functionField L (X.germToFunctionField U z) := by
    have h := ConcreteCategory.congr_hom (normalizationSectionPullback_toField X L U) z
    change b.hom ((p X L).appLE U ((p X L) ⁻¹ᵁ U) le_rfl z) = _ at h
    rwa [Scheme.Hom.appLE_eq_app] at h
  rw [hP, affineNormalizationNorm_toField, Algebra.norm_eq_prod_automorphisms]
  apply Finset.prod_congr rfl
  intro σ _
  exact (ConcreteCategory.congr_hom (normalizationSectionsToField_deck X L σ U hU) (a : B X L U)).symm

private theorem unitDLog_prod {K R ι : Type*} [Field K] [CommRing R] [Algebra K R]
    (s : Finset ι) (a : ι → Rˣ) :
    unitDLog K (∏ i ∈ s, a i) = ∑ i ∈ s, unitDLog K (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.prod_insert hi, Finset.sum_insert hi, unitDLog_mul, ih]

variable (K : Type u) [Field K] (f : X ⟶ Spec (CommRingCat.of K))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first Chern transition differential of a norm, pulled back to
the actual affine preimage, is the sum of the deck pullbacks of the
original transition differential. -/
theorem affineNormalizationNormUnit_dLog_eq_deck_sum
    (a : (normalizationSectionsOverBase K X L f |>.obj (op U))ˣ) :
    let ρ := ((schemeSectionsOverPullback K f (p X L)).app (op U)).hom
    cotangentOfAlgHom ρ (unitDLog K (affineNormalizationNormUnit X L U hU a)) =
      ∑ σ : Gal(L/X.functionField), cotangentOfAlgHom
        ((normalizationSectionsOverBaseDeck K X L f σ).app (op U)).hom (unitDLog K a) := by
  dsimp only
  simp only [cotangentOfAlgHom_unitDLog]
  have h := affineNormalizationNormUnit_pullback_eq_deck_product X L U hU a
  have hPull : ((schemeSectionsOverPullback K f (p X L)).app (op U)).hom.toRingHom =
      ((p X L).app U).hom := by
    change ((p X L).appLE U ((p X L) ⁻¹ᵁ U) le_rfl).hom = _
    rw [Scheme.Hom.appLE_eq_app]
  rw [hPull]
  let B' := (normalizationSectionsOverBase K X L f).obj (op U)
  change unitDLog K (A := B')
      (Units.map ((p X L).app U).hom.toMonoidHom (affineNormalizationNormUnit X L U hU a)) =
    ∑ σ : Gal(L/X.functionField), unitDLog K (A := B')
      (Units.map (normalizationSectionDeck X L σ U).hom.toMonoidHom a)
  rw [h, unitDLog_prod]

end

end Uniruledness.AbelianCover
