import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.Sheafify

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
  let β : (sheafify X).obj Q ⟶ F := (adjX.homEquiv Q F).symm α
  let U := PresheafOfModules.toPresheaf X.ringCatSheaf.obj
  let V := PresheafOfModules.toPresheaf Y.ringCatSheaf.obj
  let J := Opens.grothendieckTopology (TopCat.of X)
  have hβ : CategoryTheory.toSheafify J Q.presheaf ≫ U.map β.val = U.map α := by
    have h := congrArg (fun g => U.map g) ((adjX.homEquiv Q F).apply_symm_apply α)
    rw [PresheafOfModules.sheafificationAdjunction_homEquiv_apply,
      PresheafOfModules.toPresheaf_map_sheafificationHomEquiv_def] at h
    exact h
  let G := SheafOfModules.toSheaf X.ringCatSheaf
  letI (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (G.map β).1) := by
    let S := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
    let S' := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (j x)
    let e := schemePresheafModuleRestrictStalkIso j x
    letI : IsIso (S'.map (V.map η)) := by
      change IsIso (S'.map (V.map (adjY.unit.app P)))
      rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
      exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (j x) _ P.presheaf
    letI : IsIso (S.map (U.map α) ≫ e.hom.app A.val) := by
      change IsIso ((T ⋙ U ⋙ S).map η ≫ e.hom.app A.val)
      rw [e.hom.naturality]
      infer_instance
    letI : IsIso (S.map (U.map α)) := IsIso.of_isIso_comp_right _ (e.hom.app A.val)
    letI : IsIso (S.map (CategoryTheory.toSheafify J Q.presheaf)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ Q.presheaf
    letI : IsIso (S.map (CategoryTheory.toSheafify J Q.presheaf) ≫ S.map (U.map β.val)) := by
      rw [← S.map_comp, hβ]
      infer_instance
    exact IsIso.of_isIso_comp_left (S.map (CategoryTheory.toSheafify J Q.presheaf)) _
  letI : IsIso (G.map β) := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso (G.map β)
  letI : IsIso β := isIso_of_reflects_iso β G
  exact asIso β

end

end Uniruledness.AbelianCover
