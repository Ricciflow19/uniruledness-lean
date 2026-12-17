import Uniruledness.AbelianCover.CotangentCechMaps
import Uniruledness.AbelianCover.ExplicitNormalizationFaceDeckAction

/-!
# The cotangent character presheaves of the actual normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

section

variable {K : Type u} [CommRing K] {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}

/-- The simultaneous weight equations define a linear submodule. -/
def simultaneousEigenSubmodule (D : ι → V →ₗ[K] V) (w : ι → K) : Submodule K V where
  carrier := {x | ∀ g, D g x = w g • x}
  zero_mem' g := by simp
  add_mem' {x y} hx hy g := by
    change D g (x + y) = w g • (x + y)
    rw [map_add, hx g, hy g, smul_add]
  smul_mem' r x hx g := by
    change D g (r • x) = w g • (r • x)
    rw [map_smul, hx g, smul_comm]

variable {C : Type*} [Category C] (P : C ⥤ ModuleCat.{u} K)
variable (D : ι → (P ⟶ P)) (w : ι → K)

private abbrev simultaneousEigenPresheafSubmodule (U : C) :=
  simultaneousEigenSubmodule (fun g => ((D g).app U).hom) w

set_option backward.isDefEq.respectTransparency false in
/-- Restrictions of a module-valued presheaf preserve every simultaneous
weight space of its natural endomorphisms. -/
def simultaneousEigenPresheaf : C ⥤ ModuleCat.{u} K where
  obj U := ModuleCat.of K (simultaneousEigenPresheafSubmodule P D w U)
  map {U V} f := ModuleCat.ofHom (((P.map f).hom.domRestrict
    (simultaneousEigenPresheafSubmodule P D w U)).codRestrict (simultaneousEigenPresheafSubmodule P D w V)
    (fun x g => by
      change (D g).app V (P.map f x.val) = w g • P.map f x.val
      have hn := ConcreteCategory.congr_hom ((D g).naturality f).symm x.val
      change P.map f ((D g).app U x.val) = (D g).app V (P.map f x.val) at hn
      rw [← hn]
      rw [show (D g).app U x.val = w g • x.val from x.property g]
      exact (P.map f).hom.map_smul (w g) x.val))
  map_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change P.map (𝟙 U) x.val = x.val
    rw [P.map_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (P.map_comp f g) x.val

set_option backward.isDefEq.respectTransparency false in
/-- The character presheaf includes naturally into the whole presheaf. -/
def simultaneousEigenPresheafInclusion : simultaneousEigenPresheaf P D w ⟶ P where
  app U := ModuleCat.ofHom (simultaneousEigenPresheafSubmodule P D w U).subtype
  naturality U V f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

end

variable (K : Type u) [Field K] [CharZero K]

local instance characterCotangentBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

/-- The relative cotangent presheaf of the explicit normalization, viewed on base opens. -/
abbrev normalizationCotangentPresheafOnBase :=
  normalizationSectionsOverBase K (toricScheme K) (KummerField (hBranchRatio K)) (toricStructureMap K) ⋙
    cotangentModuleFunctor K

/-- The cotangent deck operator indexed by a cubic deck element. -/
def normalizationCotangentCharacterDeck {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (g : CoverCharacter) :
    normalizationCotangentPresheafOnBase K ⟶ normalizationCotangentPresheafOnBase K :=
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  let σ := ((hBranchKummerGaloisEquiv K hζ).symm g).toMul
  normalizationCotangentOverBaseDeck K (toricScheme K) (KummerField (hBranchRatio K)) (toricStructureMap K) σ

/-- At every base open, take the given character in the actual
differentials on its preimage. -/
def normalizationCotangentCharacterPresheaf {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) :
    (toricScheme K).Opensᵒᵖ ⥤ ModuleCat.{u} K :=
  simultaneousEigenPresheaf (normalizationCotangentPresheafOnBase K) (normalizationCotangentCharacterDeck K hξ)
    (fun g => ξ ^ (∑ j : Fin 3, a j * g j).val)

/-- The affine Čech complex of one actual normalization cotangent
character, with restrictions inherited from the scheme. -/
def normalizationCotangentCharacterCech {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) :
    ShortComplex (ModuleCat.{u} K) :=
  modulePresheafCechComplex (normalizationCotangentCharacterPresheaf K hξ a) (toricCechChartOpen K)

/-- Inclusion of the character complex into the cotangent complex over the base cover. -/
def normalizationCotangentCharacterCechInclusion {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) :
    normalizationCotangentCharacterCech K hξ a ⟶
      modulePresheafCechComplex (normalizationCotangentPresheafOnBase K) (toricCechChartOpen K) :=
  modulePresheafCechMap (simultaneousEigenPresheafInclusion (normalizationCotangentPresheafOnBase K)
    (normalizationCotangentCharacterDeck K hξ) (fun g => ξ ^ (∑ j : Fin 3, a j * g j).val)) (toricCechChartOpen K)

end

end Uniruledness.AbelianCover
