import Uniruledness.AppendixA.ModuleGlobalFrames
import Uniruledness.AppendixA.ModulePushforwardUnits

/-!
# Pullback of the structure module

The morphism adjoint to the structure-module map into a direct image
is an isomorphism. This follows by identifying maps from a structure
module with global sections.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u

section

variable {X : Scheme.{u}} (M : X.Modules)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at the global section `1` identifies module maps from the structure module with global sections. -/
noncomputable def globalSectionHomEquiv : Γ(M, ⊤) ≃ (structureModule X ⟶ M) where
  toFun := globalSectionHom M
  invFun φ := φ.app ⊤ (1 : Γ(X, ⊤))
  left_inv x := by
    change (globalSectionHom M x).app ⊤ (1 : Γ(X, ⊤)) = x
    rw [globalSectionHom_app_one]
    have he : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 (op (⊤ : X.Opens)) :=
      Subsingleton.elim _ _
    exact congrArg (fun a : Γ(M, ⊤) ⟶ Γ(M, ⊤) => a x)
      ((congrArg M.presheaf.map he).trans (M.presheaf.map_id (op ⊤)))
  right_inv φ := by
    apply M.unitHomEquiv.injective
    rw [globalSectionHom, Equiv.apply_symm_apply]
    apply PresheafOfModules.sections_ext
    intro V
    let U := unop V
    let j : op (⊤ : X.Opens) ⟶ V := (homOfLE (le_top : U ≤ ⊤)).op
    change M.presheaf.map j (φ.app ⊤ (1 : Γ(X, ⊤))) = φ.app U (1 : Γ(X, U))
    exact PresheafOfModules.sections_property (M.unitHomEquiv φ) j

end

set_option backward.isDefEq.respectTransparency false in
/-- The pullback of the structure module is the structure module of the source scheme. -/
noncomputable def pullbackStructureModuleIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (structureModule Y) ≅ structureModule X := by
  let F := Scheme.Modules.pullback f
  let P := Scheme.Modules.pushforward f
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let T := F.obj (structureModule Y)
  let e : T ⟶ structureModule X := (adj.homEquiv _ _).symm (pushforwardUnitMap f)
  have hb (N : X.Modules) : Function.Bijective (fun φ : structureModule X ⟶ N => e ≫ φ) := by
    let A := globalSectionHomEquiv N
    let B := globalSectionHomEquiv (P.obj N)
    let H : (structureModule X ⟶ N) ≃ (structureModule Y ⟶ P.obj N) :=
      A.symm.trans B
    let E := H.trans (adj.homEquiv (structureModule Y) N).symm
    have hpush (φ : structureModule X ⟶ N) : pushforwardUnitMap f ≫ P.map φ = H φ := by
      apply B.symm.injective
      change (pushforwardUnitMap f ≫ P.map φ).app ⊤ (1 : Γ(Y, ⊤)) = B.symm (B (A.symm φ))
      rw [Equiv.symm_apply_apply, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        pushforwardUnitMap_app_one, Scheme.Modules.pushforward_map_app]
      rfl
    have he : (fun φ : structureModule X ⟶ N => e ≫ φ) = E := by
      funext φ
      apply (adj.homEquiv (structureModule Y) N).injective
      rw [adj.homEquiv_naturality_right]
      change (adj.homEquiv (structureModule Y) (structureModule X))
          ((adj.homEquiv (structureModule Y) (structureModule X)).symm (pushforwardUnitMap f)) ≫ P.map φ =
        (adj.homEquiv (structureModule Y) N) ((adj.homEquiv (structureModule Y) N).symm (H φ))
      simp only [Equiv.apply_symm_apply, hpush]
    rw [he]
    exact E.bijective
  let r := ((hb T).surjective (𝟙 T)).choose
  have hr : e ≫ r = 𝟙 T := ((hb T).surjective (𝟙 T)).choose_spec
  have hs : r ≫ e = 𝟙 _ := by
    apply (hb (structureModule X)).injective
    change e ≫ (r ≫ e) = e ≫ 𝟙 _
    rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]
  exact ⟨e, r, hr, hs⟩

theorem pullbackStructureModuleIso_hom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (pullbackStructureModuleIso f).hom =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm (pushforwardUnitMap f) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Under pullback, multiplication by a global function becomes multiplication by its pullback. -/
theorem pullbackStructureModuleMultiply {X Y : Scheme.{u}} (f : X ⟶ Y) (a : Γ(Y, ⊤)) :
    (Scheme.Modules.pullback f).map (structureModuleMultiply Y a) ≫ (pullbackStructureModuleIso f).hom =
      (pullbackStructureModuleIso f).hom ≫ structureModuleMultiply X (f.appTop a) := by
  let P := Scheme.Modules.pushforward f
  let A := structureModule Y
  let B := structureModule X
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (adj.homEquiv A B).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right, pullbackStructureModuleIso_hom,
    Equiv.apply_symm_apply]
  apply (globalSectionHomEquiv (P.obj B)).symm.injective
  change (structureModuleMultiply Y a ≫ pushforwardUnitMap f).app ⊤ (1 : Γ(Y, ⊤)) =
    (pushforwardUnitMap f ≫ P.map (structureModuleMultiply X (f.appTop a))).app ⊤ (1 : Γ(Y, ⊤))
  have ha : (structureModuleMultiply Y a).app ⊤ (1 : Γ(Y, ⊤)) = a := structureModuleHomScalar_multiply Y a
  have hb : (structureModuleMultiply X (f.appTop a)).app ⊤ (1 : Γ(X, ⊤)) = f.appTop a :=
    structureModuleHomScalar_multiply X (f.appTop a)
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ha, pushforwardUnitMap_app, pushforwardUnitMap_app_one,
    Scheme.Modules.pushforward_map_app]
  exact hb.symm

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism obtained by pulling back multiplication by a global unit. -/
theorem pullbackStructureModuleIsoOfUnit {X Y : Scheme.{u}} (f : X ⟶ Y) (a : Γ(Y, ⊤)ˣ) :
    (pullbackStructureModuleIso f).symm ≪≫
        (Scheme.Modules.pullback f).mapIso (structureModuleIsoOfUnit Y a) ≪≫ pullbackStructureModuleIso f =
      structureModuleIsoOfUnit X (Units.map f.appTop.hom.toMonoidHom a) := by
  apply Iso.ext
  let e := pullbackStructureModuleIso f
  let F := Scheme.Modules.pullback f
  change e.inv ≫ (F.map (structureModuleMultiply Y a) ≫ e.hom) =
    structureModuleMultiply X (f.appTop a)
  rw [pullbackStructureModuleMultiply, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The structure-module isomorphism for pullback is compatible with composition. -/
theorem pullbackStructureModuleIso_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Scheme.Modules.pullbackComp f g).app (structureModule Z) ≪≫ pullbackStructureModuleIso (f ≫ g) =
      (Scheme.Modules.pullback f).mapIso (pullbackStructureModuleIso g) ≪≫ pullbackStructureModuleIso f := by
  let A := structureModule Z
  let B := structureModule X
  let F := Scheme.Modules.pullback f
  let Fg := Scheme.Modules.pullback g
  let P := Scheme.Modules.pushforward (f ≫ g)
  let adjf := Scheme.Modules.pullbackPushforwardAdjunction f
  let adjg := Scheme.Modules.pullbackPushforwardAdjunction g
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  let adjs := adjg.comp adjf
  let e := Scheme.Modules.pullbackComp f g
  let α := e.inv
  let β := (Scheme.Modules.pushforwardComp f g).hom
  have hmate : conjugateEquiv adjs adj α = β :=
    Scheme.Modules.conjugateEquiv_pullbackComp_inv f g
  have hu : adjs.unit.app A ≫ β.app ((Fg ⋙ F).obj A) = adj.unit.app A ≫ P.map (α.app A) := by
    rw [← hmate]
    exact unit_conjugateEquiv adjs adj α A
  have hcompare (u : (Fg ⋙ F).obj A ⟶ B) :
      adj.homEquiv A B (α.app A ≫ u) = adjs.homEquiv A B u ≫ β.app B := by
    rw [adj.homEquiv_unit, adjs.homEquiv_unit, Functor.map_comp, ← Category.assoc, ← hu,
      Category.assoc, ← β.naturality u, Category.assoc]
  have hcomp : adjs.homEquiv A B
      (F.map (pullbackStructureModuleIso g).hom ≫ (pullbackStructureModuleIso f).hom) =
      pushforwardUnitMap g ≫ (Scheme.Modules.pushforward g).map (pushforwardUnitMap f) := by
    change (adjg.comp adjf).homEquiv A B
      (F.map (pullbackStructureModuleIso g).hom ≫ (pullbackStructureModuleIso f).hom) = _
    rw [Adjunction.comp_homEquiv]
    change (adjg.homEquiv A ((Scheme.Modules.pushforward f).obj B))
      (adjf.homEquiv (Fg.obj A) B (F.map (pullbackStructureModuleIso g).hom ≫
        (pullbackStructureModuleIso f).hom)) = _
    rw [adjf.homEquiv_naturality_left, adjg.homEquiv_naturality_right]
    have hf := (adjf.homEquiv (structureModule Y) B).apply_symm_apply (pushforwardUnitMap f)
    have hg := (adjg.homEquiv A (structureModule Y)).apply_symm_apply (pushforwardUnitMap g)
    exact congrArg₂ (fun p q => p ≫ (Scheme.Modules.pushforward g).map q) hg hf
  have hinv : α.app A ≫ F.map (pullbackStructureModuleIso g).hom ≫ (pullbackStructureModuleIso f).hom =
      (pullbackStructureModuleIso (f ≫ g)).hom := by
    apply (adj.homEquiv A B).injective
    rw [hcompare, hcomp, pullbackStructureModuleIso_hom, Equiv.apply_symm_apply, Category.assoc]
    exact pushforwardUnitMap_comp f g
  apply Iso.ext
  change (e.app A).hom ≫ (pullbackStructureModuleIso (f ≫ g)).hom =
    F.map (pullbackStructureModuleIso g).hom ≫ (pullbackStructureModuleIso f).hom
  rw [← hinv]
  exact (e.app A).hom_inv_id_assoc _

set_option backward.isDefEq.respectTransparency false in
/-- A map that is an isomorphism on an open remains so on a square mapping into that open. -/
theorem restrictPullbackMap_isIso_of_commSq {W X Y Z : Scheme.{u}}
    (j : W ⟶ Y) (g : Y ⟶ Z) (q : W ⟶ X) (f : X ⟶ Z)
    [IsOpenImmersion j] [IsOpenImmersion f] (h : j ≫ g = q ≫ f)
    {M N : Z.Modules} (φ : M ⟶ N) [IsIso ((Scheme.Modules.restrictFunctor f).map φ)] :
    IsIso ((Scheme.Modules.restrictFunctor j).map ((Scheme.Modules.pullback g).map φ)) := by
  let F := Scheme.Modules.pullback g ⋙ Scheme.Modules.restrictFunctor j
  let G := Scheme.Modules.restrictFunctor f ⋙ Scheme.Modules.pullback q
  let η : F ≅ G :=
    Functor.isoWhiskerLeft (Scheme.Modules.pullback g) (Scheme.Modules.restrictFunctorIsoPullback j) ≪≫
      Scheme.Modules.pullbackComp j g ≪≫ Scheme.Modules.pullbackCongr h ≪≫
      (Scheme.Modules.pullbackComp q f).symm ≪≫
        Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback f).symm (Scheme.Modules.pullback q)
  let _ : IsIso (G.map φ) := by
    change IsIso ((Scheme.Modules.pullback q).map ((Scheme.Modules.restrictFunctor f).map φ))
    infer_instance
  have hn : F.map φ ≫ η.hom.app N = η.hom.app M ≫ G.map φ := η.hom.naturality φ
  let _ : IsIso (F.map φ ≫ η.hom.app N) := hn.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_right (F.map φ) (η.hom.app N)

end Uniruledness.AppendixA
