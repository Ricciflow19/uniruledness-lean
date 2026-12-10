import Uniruledness.AbelianCover.SchemeCotangentPresheaf
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The module-valued section presheaf over the coefficient ring
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

/-- The action of the ground ring on sections of a scheme module. -/
def schemeModuleGroundAction (M : X.Modules) (U : X.Opens) : Module K Γ(M, U) :=
  Module.compHom _ (schemeSectionsGroundHom K f U).hom

private abbrev schemeModuleGroundSections (M : X.Modules) (U : X.Opensᵒᵖ) : ModuleCat.{u} K :=
  letI := schemeModuleGroundAction K f M U.unop
  ModuleCat.of K Γ(M, U.unop)

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Section restrictions of a scheme module are linear over the
coefficient ring of the structure morphism. -/
def schemeModuleGroundPresheaf (M : X.Modules) : X.Opensᵒᵖ ⥤ ModuleCat.{u} K where
  obj := schemeModuleGroundSections K f M
  map {U V} i := by
    letI := schemeModuleGroundAction K f M U.unop
    letI := schemeModuleGroundAction K f M V.unop
    exact ModuleCat.ofHom
      { toFun := fun x => M.presheaf.map i x
        map_add' := fun x y => (M.presheaf.map i).hom.map_add x y
        map_smul' := fun r x => by
          let N := Γ(M, U.unop)
          let P := Γ(M, V.unop)
          letI : Module Γ(X, U.unop) N := (M.val.obj U).isModule
          letI : Module Γ(X, V.unop) P := (M.val.obj V).isModule
          let a := schemeSectionsGroundHom K f U.unop
          let b := schemeSectionsGroundHom K f V.unop
          let y : P := M.val.map i x
          have hy := M.val.map_smul i (a r) x
          change (M.presheaf.map i (a r • (x : N)) : P) =
            (X.presheaf.map i (a r) : Γ(X, V.unop)) • y at hy
          change (M.presheaf.map i (a r • (x : N)) : P) = b r • y
          exact hy.trans (congrArg (fun t : Γ(X, V.unop) => t • y)
            (ConcreteCategory.congr_hom (schemeSectionsGroundHom_naturality K f i) r)) }
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro x
    change M.presheaf.map (𝟙 U) x = x
    rw [M.presheaf.map_id]
    rfl
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom (M.presheaf.map_comp i j) x

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A morphism of scheme modules gives a natural morphism of section
presheaves over the common coefficient ring. -/
def schemeModuleGroundPresheafMap {M N : X.Modules} (p : M ⟶ N) :
    schemeModuleGroundPresheaf K f M ⟶ schemeModuleGroundPresheaf K f N where
  app U := by
    letI := schemeModuleGroundAction K f M U.unop
    letI := schemeModuleGroundAction K f N U.unop
    exact ModuleCat.ofHom
      { toFun := fun x => p.app U.unop x
        map_add' := fun x y => (p.app U.unop).hom.map_add x y
        map_smul' := fun r x => p.app_smul (schemeSectionsGroundHom K f U.unop r) x }
  naturality U V i := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom (p.mapPresheaf.naturality i) x

end

end Uniruledness.AbelianCover
