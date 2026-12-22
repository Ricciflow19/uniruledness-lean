import Uniruledness.AppendixA.RestrictionUnits

/-!
# Composition of restrictions of frames

Restriction of a chosen trivialization is compatible with composition
of open immersions and with change of frame.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
variable [IsOpenImmersion f] [IsOpenImmersion g]

/-- Restrict a trivialization of a module along an open immersion. -/
noncomputable def restrictFrame {M : Y.Modules} (e : M ≅ structureModule Y) :
    M.restrict f ≅ structureModule X :=
  (Scheme.Modules.restrictFunctor f).mapIso e ≪≫ Scheme.Modules.restrictUnitIso f

set_option backward.isDefEq.respectTransparency false in
theorem restrictFrame_change {M : Y.Modules} (e₁ e₂ : M ≅ structureModule Y) :
    (restrictFrame f e₁).symm ≪≫ restrictFrame f e₂ =
      structureModuleIsoRestrict f (e₁.symm ≪≫ e₂) := by
  apply Iso.ext
  simp [restrictFrame, structureModuleIsoRestrict, Functor.mapIso, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem restrictStructureUnit_comp :
    (Scheme.Modules.restrictFunctorComp f g).app (structureModule Z) ≪≫
      restrictFrame f (Scheme.Modules.restrictUnitIso g) =
        Scheme.Modules.restrictUnitIso (f ≫ g) := by
  apply Iso.ext
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let U := unop V
  exact (congrArg (fun h : Γ(Z, (f ≫ g) ''ᵁ U) ≅ Γ(X, U) => h.hom x)
    (Scheme.Hom.comp_appIso f g U)).symm

set_option backward.isDefEq.respectTransparency false in
theorem restrictFrame_comp {M : Z.Modules} (e : M ≅ structureModule Z) :
    (Scheme.Modules.restrictFunctorComp f g).app M ≪≫ restrictFrame f (restrictFrame g e) =
      restrictFrame (f ≫ g) e := by
  apply Iso.ext
  change ((Scheme.Modules.restrictFunctorComp f g).hom.app M) ≫
      (Scheme.Modules.restrictFunctor f).map ((Scheme.Modules.restrictFunctor g).map e.hom ≫
        (Scheme.Modules.restrictUnitIso g).hom) ≫ (Scheme.Modules.restrictUnitIso f).hom = _
  simp only [Functor.map_comp, Category.assoc]
  have hn := (Scheme.Modules.restrictFunctorComp f g).hom.naturality_assoc e.hom
    ((Scheme.Modules.restrictFunctor f).map (Scheme.Modules.restrictUnitIso g).hom ≫
      (Scheme.Modules.restrictUnitIso f).hom)
  refine hn.symm.trans ?_
  exact congrArg ((Scheme.Modules.restrictFunctor (f ≫ g)).map e.hom ≫ ·)
    (congrArg Iso.hom (restrictStructureUnit_comp f g))

set_option backward.isDefEq.respectTransparency false in
theorem restrictFrame_postcomp {M : Y.Modules}
    (e : M ≅ structureModule Y) (d : structureModule Y ≅ structureModule Y) :
    restrictFrame f (e ≪≫ d) = restrictFrame f e ≪≫ structureModuleIsoRestrict f d := by
  apply Iso.ext
  simp [restrictFrame, structureModuleIsoRestrict, Functor.mapIso, Category.assoc]

end Uniruledness.AppendixA
