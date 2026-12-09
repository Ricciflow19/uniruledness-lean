import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicGeometry.Scheme
import Uniruledness.AbelianCover.CotangentAlgebraMaps

/-!
# Kähler differentials of section rings of a scheme over an affine base
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

variable (K : Type u) [CommRing K]

/-- The relative differential module is functorial on commutative
algebras over the coefficient ring. -/
noncomputable def cotangentModuleFunctor : CommAlgCat.{u} K ⥤ ModuleCat.{u} K where
  obj A := ModuleCat.of K (Ω[A⁄K])
  map f := ModuleCat.ofHom (cotangentOfAlgHom f.hom)
  map_id A := by
    apply ModuleCat.hom_ext
    exact cotangentOfAlgHom_id
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact cotangentOfAlgHom_comp f.hom g.hom

variable {X : Scheme.{u}}

/-- Pull back constants from the affine base to any open in the scheme. -/
noncomputable def schemeSectionsGroundHom (f : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) :
    CommRingCat.of K ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ U (by simp)

set_option backward.isDefEq.respectTransparency false in
theorem schemeSectionsGroundHom_naturality (f : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opensᵒᵖ} (i : U ⟶ V) :
    schemeSectionsGroundHom K f U.unop ≫ X.presheaf.map i = schemeSectionsGroundHom K f V.unop := by
  unfold schemeSectionsGroundHom
  rw [Category.assoc, Scheme.Hom.appLE_map]

/-- The structure presheaf with each section ring equipped with its
algebra structure from the morphism to the affine base. -/
noncomputable def schemeSectionsOver (f : X ⟶ Spec (CommRingCat.of K)) :
    X.Opensᵒᵖ ⥤ CommAlgCat.{u} K :=
  (show X.Opensᵒᵖ ⥤ Under (CommRingCat.of K) from
    { obj := fun U => Under.mk (schemeSectionsGroundHom K f U.unop)
      map := fun i => Under.homMk (X.presheaf.map i) (schemeSectionsGroundHom_naturality K f i)
      map_id := fun U => by ext; simp
      map_comp := fun i j => by ext; simp }) ⋙
    (CommAlgCat.commAlgCatEquivUnder (CommRingCat.of K)).inverse

/-- The presheaf whose value on an open is the module of Kähler
differentials of its section ring over the base. Its Čech complex is the
affine cotangent complex used in the covering calculation. -/
noncomputable def schemeCotangentPresheaf (f : X ⟶ Spec (CommRingCat.of K)) :
    X.Opensᵒᵖ ⥤ ModuleCat.{u} K :=
  schemeSectionsOver K f ⋙ cotangentModuleFunctor K

end Uniruledness.AbelianCover
