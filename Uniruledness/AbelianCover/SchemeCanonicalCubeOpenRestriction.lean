import Uniruledness.AbelianCover.CanonicalCubeAlgebraEquiv
import Uniruledness.AbelianCover.SchemeCanonicalCubeRestriction
import Uniruledness.AbelianCover.SchemeCotangentDerivationOpenImmersion
import Uniruledness.AbelianCover.SchemeModuleSheafificationOpenRestriction

/-!
# Restricting the actual canonical cube along an open immersion
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X Y : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of K)) (j : Y ⟶ X) [IsOpenImmersion j]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 13500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The relative canonical presheaf cube commutes with the coordinate
identification along an open immersion. -/
def schemeCanonicalCubePresheafOpenRestrictionIso (n : ℕ) :
    (schemePresheafModuleRestrict j).obj (schemeCanonicalCubePresheaf K f n) ≅
      schemeCanonicalCubePresheaf K (j ≫ f) n := by
  let PX := schemeCanonicalCubePresheaf K f n
  let PY := schemeCanonicalCubePresheaf K (j ≫ f) n
  let PR := (schemePresheafModuleRestrict j).obj PX
  let EX U := (schemeSectionsOver K f).obj (op (j ''ᵁ U))
  let EY U := (schemeSectionsOver K (j ≫ f)).obj (op U)
  let e (U : Y.Opens) := schemeSectionOpenImmersionAlgEquiv K f j U
  let E (U : Y.Opensᵒᵖ) : PR.obj U ≅ PY.obj U :=
    (canonicalCubeOfAlgEquiv n (e U.unop)).toModuleIso
  refine PresheafOfModules.isoMk E ?_
  intro U V h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let r : EX U.unop →ₐ[K] EX V.unop := ((schemeSectionsOver K f).map (j.opensFunctor.map h.unop).op).hom
  let s : EY U.unop →ₐ[K] EY V.unop := ((schemeSectionsOver K (j ≫ f)).map h).hom
  have hr : (PR.map h).hom x = canonicalCubeOfAlgHom n r x :=
    schemeCanonicalCubePresheaf_map_apply K f n (j.opensFunctor.map h.unop).op x
  have hs (y : PY.obj U) : (PY.map h).hom y = canonicalCubeOfAlgHom n s y :=
    schemeCanonicalCubePresheaf_map_apply K (j ≫ f) n h y
  change (E V).hom ((PR.map h).hom x) = (PY.map h).hom ((E U).hom x)
  rw [hr, hs]
  change canonicalCubeOfAlgHom n (e V.unop).toAlgHom (canonicalCubeOfAlgHom n r x) =
    canonicalCubeOfAlgHom n s (canonicalCubeOfAlgHom n (e U.unop).toAlgHom x)
  have he : s.comp (e U.unop).toAlgHom = (e V.unop).toAlgHom.comp r :=
    schemeSectionOpenImmersionAlgEquiv_natural K f j h.unop
  calc
    _ = canonicalCubeOfAlgHom n ((e V.unop).toAlgHom.comp r) x :=
      (DFunLike.congr_fun (canonicalCubeOfAlgHom_comp n r (e V.unop).toAlgHom) x).symm
    _ = canonicalCubeOfAlgHom n (s.comp (e U.unop).toAlgHom) x :=
      congrArg (fun q => canonicalCubeOfAlgHom n q x) he.symm
    _ = _ := DFunLike.congr_fun (canonicalCubeOfAlgHom_comp n (e U.unop).toAlgHom s) x

/-- The actual sheafified canonical cube restricts to the actual
canonical cube on the open scheme. -/
def schemeCanonicalCubeOpenRestrictionIso (n : ℕ) :
    (schemeCanonicalCube K f n).restrict j ≅ schemeCanonicalCube K (j ≫ f) n :=
  (schemePresheafModuleSheafificationRestrictIso j (schemeCanonicalCubePresheaf K f n)).symm ≪≫
    (PresheafOfModules.sheafification (R := Y.ringCatSheaf) (𝟙 Y.ringCatSheaf.obj)).mapIso
      (schemeCanonicalCubePresheafOpenRestrictionIso K f j n)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 13500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the actual canonical cubes carries sheafified
sections by the comparison of the canonical presheaves. -/
theorem schemeCanonicalCubeOpenRestrictionIso_inv_unit_app (n : ℕ) (U : Y.Opens)
    (s : (schemeCanonicalCubePresheaf K (j ≫ f) n).obj (op U)) :
    (schemeCanonicalCubeOpenRestrictionIso K f j n).inv.app U
      (((PresheafOfModules.sheafificationAdjunction (R := Y.ringCatSheaf)
        (𝟙 Y.ringCatSheaf.obj)).unit.app (schemeCanonicalCubePresheaf K (j ≫ f) n)).app (op U) s) =
    ((PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj)).unit.app (schemeCanonicalCubePresheaf K f n)).app (op (j ''ᵁ U))
      ((schemeCanonicalCubePresheafOpenRestrictionIso K f j n).inv.app (op U) s) := by
  let PX := schemeCanonicalCubePresheaf K f n
  let PY := schemeCanonicalCubePresheaf K (j ≫ f) n
  let PR := (schemePresheafModuleRestrict j).obj PX
  let E := schemeCanonicalCubePresheafOpenRestrictionIso K f j n
  let G := schemePresheafModuleSheafificationRestrictIso j PX
  let adj := PresheafOfModules.sheafificationAdjunction (R := Y.ringCatSheaf) (𝟙 Y.ringCatSheaf.obj)
  let F := PresheafOfModules.sheafification (R := Y.ringCatSheaf) (𝟙 Y.ringCatSheaf.obj)
  let η := adj.unit
  have h := ConcreteCategory.congr_hom
    (congrArg (fun a => a.app (op U)) (η.naturality E.inv)) s
  change (η.app PR).app (op U) (E.inv.app (op U) s) =
    (F.map E.inv).app U ((η.app PY).app (op U) s) at h
  change G.hom.app U ((F.map E.inv).app U ((η.app PY).app (op U) s)) = _
  rw [← h]
  exact schemePresheafModuleSheafificationRestrictIso_hom_unit_app j PX U (E.inv.app (op U) s)

end

end Uniruledness.AbelianCover
