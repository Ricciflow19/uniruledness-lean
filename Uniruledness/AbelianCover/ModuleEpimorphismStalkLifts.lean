import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Topology.Sheaves.Skyscraper

/-!
# Local lifts along epimorphisms of scheme modules
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable (X : Scheme.{u})

set_option maxHeartbeats 3800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Forgetting to abelian sheaves preserves epimorphisms of scheme modules.
Both cokernels are obtained from the presheaf cokernel by sheafification. -/
theorem schemeModule_epi_toSheaf {M N : X.Modules} (f : M ⟶ N) [Epi f] :
    Epi ((SheafOfModules.toSheaf X.ringCatSheaf).map f) := by
  let R := X.ringCatSheaf
  let F := SheafOfModules.forget R
  let Q := PresheafOfModules.sheafification (𝟙 R.obj)
  let E := SheafOfModules.toSheaf R
  let e := asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit
  let g := F.map f
  have hc : Q.map g ≫ (e.app N).hom = (e.app M).hom ≫ f := e.hom.naturality f
  have hg : Q.map g = ((e.app M).hom ≫ f) ≫ (e.app N).inv := by
    calc
      _ = (Q.map g ≫ (e.app N).hom) ≫ (e.app N).inv := by simp [Category.assoc]
      _ = _ := congrArg (fun a => a ≫ (e.app N).inv) hc
  letI : Epi (Q.map g) := by rw [hg]; infer_instance
  letI : PreservesFiniteColimits (Q ⋙ E) :=
    preservesFiniteColimits_of_natIso (PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)).symm
  have hz : IsZero (Q.obj (cokernel g)) :=
    (isZero_cokernel_of_epi (Q.map g)).of_iso (PreservesCokernel.iso Q g)
  have hz' : IsZero (cokernel ((Q ⋙ E).map g)) :=
    (Functor.map_isZero E hz).of_iso (PreservesCokernel.iso (Q ⋙ E) g).symm
  letI : Epi (E.map (Q.map g)) := by
    constructor
    intro W a b hab
    apply sub_eq_zero.mp
    have h0 : (Q ⋙ E).map g ≫ (a - b) = 0 := by
      rw [Preadditive.comp_sub, CategoryTheory.Functor.comp_map, hab, sub_self]
    have hDesc := cokernel.π_desc ((Q ⋙ E).map g) (a - b) h0
    rw [hz'.eq_of_src _ 0, comp_zero] at hDesc
    exact hDesc.symm
  have he : E.map f = (E.map (e.app M).inv ≫ E.map (Q.map g)) ≫ E.map (e.app N).hom := by
    rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, hc, Iso.inv_hom_id_assoc]
  rw [show (SheafOfModules.toSheaf X.ringCatSheaf).map f = E.map f from rfl, he]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- An epimorphism of scheme modules is surjective on the underlying
abelian stalks. -/
theorem schemeModule_epi_surjective_stalk {M N : X.Modules} (f : M ⟶ N) [Epi f] (x : X) :
    Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.mapPresheaf) := by
  let E := SheafOfModules.toSheaf X.ringCatSheaf
  letI : Epi (E.map f) := schemeModule_epi_toSheaf X f
  let G := TopCat.Sheaf.forget AddCommGrpCat.{u} (TopCat.of X) ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  change Function.Surjective (G.map (E.map f))
  exact (AddCommGrpCat.epi_iff_surjective (G.map (E.map f))).mp inferInstance

end Uniruledness.AbelianCover
