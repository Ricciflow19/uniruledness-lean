import Uniruledness.AppendixA.ModulePullbackUnit
import Uniruledness.AppendixA.FrameRestriction

/-!
# Pullback of local frames

A module trivialization pulls back to a trivialization. Restriction along
an open immersion agrees with this pullback construction.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u

/-- Pull a frame back along a morphism of schemes. -/
noncomputable def pullbackFrame {X Y : Scheme.{u}} (f : X ⟶ Y) {M : Y.Modules}
    (e : M ≅ structureModule Y) : (Scheme.Modules.pullback f).obj M ≅ structureModule X :=
  (Scheme.Modules.pullback f).mapIso e ≪≫ pullbackStructureModuleIso f

set_option backward.isDefEq.respectTransparency false in
theorem pullbackFrame_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {M : Z.Modules} (e : M ≅ structureModule Z) :
    (Scheme.Modules.pullbackComp f g).app M ≪≫ pullbackFrame (f ≫ g) e =
      pullbackFrame f (pullbackFrame g e) := by
  apply Iso.ext
  let n := (Scheme.Modules.pullbackComp f g).hom
  let F := Scheme.Modules.pullback f
  let G := Scheme.Modules.pullback g
  let P := Scheme.Modules.pullback (f ≫ g)
  let ef := pullbackStructureModuleIso f
  let eg := pullbackStructureModuleIso g
  let ec := pullbackStructureModuleIso (f ≫ g)
  change n.app M ≫ P.map e.hom ≫ ec.hom =
    F.map (G.map e.hom ≫ eg.hom) ≫ ef.hom
  rw [F.map_comp, Category.assoc, ← n.naturality_assoc]
  exact congrArg ((G ⋙ F).map e.hom ≫ ·) (congrArg Iso.hom (pullbackStructureModuleIso_comp f g))

set_option backward.isDefEq.respectTransparency false in
theorem pullbackFrame_change {X Y : Scheme.{u}} (f : X ⟶ Y) {M : Y.Modules}
    (e d : M ≅ structureModule Y) :
    (pullbackFrame f e).symm ≪≫ pullbackFrame f d =
      (pullbackStructureModuleIso f).symm ≪≫
        (Scheme.Modules.pullback f).mapIso (e.symm ≪≫ d) ≪≫ pullbackStructureModuleIso f := by
  apply Iso.ext
  simp [pullbackFrame, Functor.mapIso, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem restrictFunctorIsoPullback_structureModule {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (Scheme.Modules.restrictFunctorIsoPullback f).app (structureModule Y) ≪≫ pullbackStructureModuleIso f =
      Scheme.Modules.restrictUnitIso f := by
  let A := structureModule Y
  let B := structureModule X
  let P := Scheme.Modules.pushforward f
  let adj := Scheme.Modules.restrictAdjunction f
  let adj' := Scheme.Modules.pullbackPushforwardAdjunction f
  have hR : (adj.homEquiv A B).symm (pushforwardUnitMap f) = (Scheme.Modules.restrictUnitIso f).hom := by
    rw [Adjunction.homEquiv_counit]
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let U := unop V
    change X.presheaf.map (eqToHom (f.preimage_image_eq U).symm).op
        ((pushforwardUnitMap f).app (f ''ᵁ U) x) = (f.appIso U).hom x
    rw [pushforwardUnitMap_app, f.appIso_hom]
    rfl
  apply Iso.ext
  change (adj.leftAdjointUniq adj').hom.app A ≫ (pullbackStructureModuleIso f).hom = _
  apply (adj.homEquiv A B).injective
  rw [adj.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app]
  have hh : adj'.unit.app A ≫ P.map (pullbackStructureModuleIso f).hom = pushforwardUnitMap f := by
    calc
      _ = adj'.homEquiv A B (pullbackStructureModuleIso f).hom :=
        (adj'.homEquiv_unit A B (pullbackStructureModuleIso f).hom).symm
      _ = _ := (adj'.homEquiv A B).apply_symm_apply (pushforwardUnitMap f)
  rw [hh, ← hR, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
theorem restrictFrame_eq_pullbackFrame {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M : Y.Modules} (e : M ≅ structureModule Y) :
    restrictFrame f e = (Scheme.Modules.restrictFunctorIsoPullback f).app M ≪≫ pullbackFrame f e := by
  apply Iso.ext
  let i := (Scheme.Modules.restrictFunctorIsoPullback f).hom
  let F := Scheme.Modules.restrictFunctor f
  let G := Scheme.Modules.pullback f
  change F.map e.hom ≫ (Scheme.Modules.restrictUnitIso f).hom =
    i.app M ≫ G.map e.hom ≫ (pullbackStructureModuleIso f).hom
  rw [← i.naturality_assoc]
  exact congrArg (F.map e.hom ≫ ·) (congrArg Iso.hom (restrictFunctorIsoPullback_structureModule f)).symm

set_option backward.isDefEq.respectTransparency false in
theorem pullbackFrame_congr {X Y : Scheme.{u}} (f g : X ⟶ Y) (h : f = g)
    {M : Y.Modules} (e : M ≅ structureModule Y) :
    (Scheme.Modules.pullbackCongr h).app M ≪≫ pullbackFrame g e = pullbackFrame f e := by
  subst g
  change Iso.refl ((Scheme.Modules.pullback f).obj M) ≪≫ pullbackFrame f e = pullbackFrame f e
  rw [Iso.refl_trans]

/-- Comparing pullback along one map with pullback through a factorization. -/
theorem pullbackFrame_onFactorization {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k) {M : Z.Modules} (e : M ≅ structureModule Z) :
    (Scheme.Modules.pullbackCongr h.symm).app M ≪≫ (Scheme.Modules.pullbackComp f g).symm.app M ≪≫
      pullbackFrame f (pullbackFrame g e) = pullbackFrame k e := by
  rw [← pullbackFrame_comp]
  let γ := (Scheme.Modules.pullbackCongr h.symm).app M
  let ε := (Scheme.Modules.pullbackComp f g).app M
  change γ ≪≫ ε.symm ≪≫ ε ≪≫ pullbackFrame (f ≫ g) e = pullbackFrame k e
  rw [Iso.symm_self_id_assoc]
  exact pullbackFrame_congr k (f ≫ g) h.symm e

set_option backward.isDefEq.respectTransparency false in
/-- The change-of-frame unit pulls back by the map on global rings. -/
theorem pullbackFrame_change_unit {X Y : Scheme.{u}} (f : X ⟶ Y) {M : Y.Modules}
    (e d : M ≅ structureModule Y) :
    structureModuleIsoUnit X ((pullbackFrame f e).symm ≪≫ pullbackFrame f d) =
      Units.map f.appTop.hom.toMonoidHom (structureModuleIsoUnit Y (e.symm ≪≫ d)) := by
  let a := structureModuleIsoUnit Y (e.symm ≪≫ d)
  have ha : structureModuleIsoOfUnit Y a = e.symm ≪≫ d :=
    (structureModuleUnitsEquiv Y).apply_symm_apply _
  change structureModuleIsoUnit X ((pullbackFrame f e).symm ≪≫ pullbackFrame f d) =
    Units.map f.appTop.hom.toMonoidHom a
  rw [pullbackFrame_change, ← ha, pullbackStructureModuleIsoOfUnit]
  exact (structureModuleUnitsEquiv X).symm_apply_apply _

end Uniruledness.AppendixA
