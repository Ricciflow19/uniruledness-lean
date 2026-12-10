import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.Sheafify
import Uniruledness.AppendixA.ModuleGlobalFrames

/-!
# Module sheafification commutes with open restriction
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

noncomputable section

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

/-- Restrict a presheaf of modules to an open subscheme by evaluating
on the corresponding open images. -/
def schemePresheafModuleRestrict : Y.PresheafOfModules ⥤ X.PresheafOfModules :=
  let e : X.presheaf ⟶ j.opensFunctor.op ⋙ Y.presheaf := { app U := (j.appIso U.unop).inv }
  PresheafOfModules.pushforward (Functor.whiskerRight e (forget₂ CommRingCat RingCat))

set_option backward.isDefEq.respectTransparency false in
private def schemePresheafModuleRestrictStalkIso (x : X) :
    schemePresheafModuleRestrict j ⋙ PresheafOfModules.toPresheaf X.ringCatSheaf.obj ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x ≅
    PresheafOfModules.toPresheaf Y.ringCatSheaf.obj ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (j x) :=
  haveI := Functor.initial_of_adjunction (j.isOpenEmbedding.adjunctionNhds x)
  (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj ⋙
    (Functor.whiskeringLeft (OpenNhds (j x))ᵒᵖ Y.Opensᵒᵖ AddCommGrpCat.{u}).obj
      (OpenNhds.inclusion (j x)).op).isoWhiskerLeft
    (Functor.Final.colimIso (j.isOpenEmbedding.functorNhds x).op)

private abbrev sheafify (Z : Scheme.{u}) : Z.PresheafOfModules ⥤ Z.Modules :=
  PresheafOfModules.sheafification (R := Z.ringCatSheaf) (𝟙 Z.ringCatSheaf.obj)

private def schemePresheafModuleSheafificationRestrictHom (P : Y.PresheafOfModules) :
    (sheafify X).obj ((schemePresheafModuleRestrict j).obj P) ⟶ ((sheafify Y).obj P).restrict j :=
  let adjX := PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
  let adjY := PresheafOfModules.sheafificationAdjunction (R := Y.ringCatSheaf) (𝟙 Y.ringCatSheaf.obj)
  (adjX.homEquiv _ _).symm ((schemePresheafModuleRestrict j).map (adjY.unit.app P))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Sheafifying the open restriction of a module presheaf gives the
open restriction of its sheafification. -/
def schemePresheafModuleSheafificationRestrictIso (P : Y.PresheafOfModules) :
    (sheafify X).obj ((schemePresheafModuleRestrict j).obj P) ≅ ((sheafify Y).obj P).restrict j := by
  let T := schemePresheafModuleRestrict j
  let A := (sheafify Y).obj P
  let F := A.restrict j
  let Q := T.obj P
  let adjX := PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
  let adjY := PresheafOfModules.sheafificationAdjunction (R := Y.ringCatSheaf) (𝟙 Y.ringCatSheaf.obj)
  let η := adjY.unit.app P
  let α : Q ⟶ F.val := T.map η
  let β := schemePresheafModuleSheafificationRestrictHom j P
  let U := PresheafOfModules.toPresheaf X.ringCatSheaf.obj
  let V := PresheafOfModules.toPresheaf Y.ringCatSheaf.obj
  let J := Opens.grothendieckTopology (TopCat.of X)
  have hβ : CategoryTheory.toSheafify J Q.presheaf ≫ U.map β.val = U.map α := by
    have h := congrArg (fun g => U.map g) ((adjX.homEquiv Q F).apply_symm_apply α)
    rw [PresheafOfModules.sheafificationAdjunction_homEquiv_apply,
      PresheafOfModules.toPresheaf_map_sheafificationHomEquiv_def] at h
    exact h
  let B : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨((sheafify X).obj Q).presheaf, ((sheafify X).obj Q).isSheaf⟩
  let C : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨F.presheaf, F.isSheaf⟩
  let g : B ⟶ C := ⟨(Scheme.Modules.toPresheaf X).map β⟩
  letI (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map g.1) := by
    let S := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
    let S' := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (j x)
    let e := schemePresheafModuleRestrictStalkIso j x
    letI : IsIso (S'.map (V.map η)) := by
      change IsIso (S'.map (V.map (adjY.unit.app P)))
      rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
      exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (j x) _ P.presheaf
    have hNat : S.map (U.map α) ≫ e.hom.app A.val = e.hom.app P ≫ S'.map (V.map η) :=
      e.hom.naturality η
    letI : IsIso (S.map (U.map α) ≫ e.hom.app A.val) := by
      rw [hNat]
      infer_instance
    letI : IsIso (S.map (U.map α)) := IsIso.of_isIso_comp_right _ (e.hom.app A.val)
    let a := S.map (CategoryTheory.toSheafify J Q.presheaf)
    letI : IsIso a :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ Q.presheaf
    have hComp : a ≫ S.map (U.map β.val) = S.map (U.map α) := by
      dsimp only [a]
      rw [← S.map_comp, hβ]
    letI : IsIso (a ≫ S.map (U.map β.val)) := hComp.symm ▸ inferInstanceAs (IsIso (S.map (U.map α)))
    exact IsIso.of_isIso_comp_left a (S.map (U.map β.val))
  letI : IsIso g := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso g
  letI : IsIso ((Scheme.Modules.toPresheaf X).map β) := Functor.map_isIso (TopCat.Sheaf.forget _ _) g
  letI : IsIso β := isIso_of_reflects_iso β (Scheme.Modules.toPresheaf X)
  exact asIso β

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison for open restriction carries the sheafified
presheaf section to the sheafification of that section on the image open. -/
theorem schemePresheafModuleSheafificationRestrictIso_hom_unit_app (P : Y.PresheafOfModules)
    (U : X.Opens) (s : P.obj (op (j ''ᵁ U))) :
    (schemePresheafModuleSheafificationRestrictIso j P).hom.app U
      (((PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).unit.app
        ((schemePresheafModuleRestrict j).obj P)).app (op U) s) =
    ((PresheafOfModules.sheafificationAdjunction (R := Y.ringCatSheaf) (𝟙 Y.ringCatSheaf.obj)).unit.app P).app
      (op (j ''ᵁ U)) s := by
  let adjX := PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
  let adjY := PresheafOfModules.sheafificationAdjunction (R := Y.ringCatSheaf) (𝟙 Y.ringCatSheaf.obj)
  let Q := (schemePresheafModuleRestrict j).obj P
  let F := ((sheafify Y).obj P).restrict j
  let G := SheafOfModules.forget X.ringCatSheaf ⋙ PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)
  let α : Q ⟶ F.val := (schemePresheafModuleRestrict j).map (adjY.unit.app P)
  let β := schemePresheafModuleSheafificationRestrictHom j P
  have hβ : adjX.unit.app Q ≫ G.map β = α := by
    change (adjX.homEquiv Q F) ((adjX.homEquiv Q F).symm α) = α
    exact (adjX.homEquiv Q F).apply_symm_apply α
  have h := congrArg (fun k : Q ⟶ F.val => k.app (op U)) hβ
  exact ConcreteCategory.congr_hom h (show Q.obj (op U) from s)

end

end Uniruledness.AbelianCover
