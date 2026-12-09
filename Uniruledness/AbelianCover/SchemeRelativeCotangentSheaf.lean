import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.AddCommGrpCat
import Uniruledness.AbelianCover.SchemeCotangentPresheaf

/-!
# The sheaf of relative Kähler differentials over an affine coefficient ring
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory PresheafOfModulesOfCommRing

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

/-- Pullback of the ground ring into the structure sheaf, before taking
relative differentials. -/
def schemeSectionsGroundNatTrans : (Functor.const _).obj (CommRingCat.of K) ⟶ X.presheaf where
  app U := schemeSectionsGroundHom K f U.unop
  naturality U V i := by
    change 𝟙 _ ≫ schemeSectionsGroundHom K f V.unop = schemeSectionsGroundHom K f U.unop ≫ X.presheaf.map i
    rw [Category.id_comp, schemeSectionsGroundHom_naturality]

/-- Relative Kähler differential modules with their structure-ring actions
and their restriction maps. -/
def schemeRelativeCotangentPresheaf : PresheafOfModulesOfCommRing.{u} X.presheaf :=
  DifferentialsConstruction.relativeDifferentials' (schemeSectionsGroundNatTrans K f)

/-- The presheaf universal derivation is compatible with restriction. -/
def schemeRelativeCotangentDerivation :
    (schemeRelativeCotangentPresheaf K f).Derivation' (schemeSectionsGroundNatTrans K f) :=
  DifferentialsConstruction.derivation' (schemeSectionsGroundNatTrans K f)

theorem schemeRelativeCotangentDerivation_universal :
    Nonempty (schemeRelativeCotangentDerivation K f).Universal :=
  ⟨DifferentialsConstruction.isUniversal' (schemeSectionsGroundNatTrans K f)⟩

/-- Sheafify the presheaf of relative differentials as a module over the
actual structure sheaf of the scheme. -/
def schemeRelativeCotangentSheaf : X.Modules :=
  (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).obj
    (schemeRelativeCotangentPresheaf K f)

end

end Uniruledness.AbelianCover
