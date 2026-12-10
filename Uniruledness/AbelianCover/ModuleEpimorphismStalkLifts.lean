import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Topology.Sheaves.Skyscraper

/-!
# Local lifts along epimorphisms of scheme modules
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

variable (X : Scheme.{u})

set_option maxHeartbeats 3800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- Forgetting to abelian sheaves preserves epimorphisms of scheme modules.
Both cokernels are obtained from the presheaf cokernel by sheafification. -/
theorem schemeModule_epi_toSheaf {M N : X.Modules} (f : M ⟶ N) [Epi f] :
    Epi ((SheafOfModules.toSheaf X.ringCatSheaf).map f) := by
  let R := X.ringCatSheaf
  let F := SheafOfModules.forget R
  let Q := PresheafOfModules.sheafification (𝟙 R.obj)
  let E := SheafOfModules.toSheaf R
  let e : F ⋙ Q ≅ 𝟭 (SheafOfModules R) :=
    asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit
  let g := F.map f
  have hc : Q.map g ≫ (e.app N).hom = (e.app M).hom ≫ f := e.hom.naturality f
  have hg : Q.map g = ((e.app M).hom ≫ f) ≫ (e.app N).inv := by
    calc
      _ = (Q.map g ≫ (e.app N).hom) ≫ (e.app N).inv := by
        rw [Category.assoc, (e.app N).hom_inv_id]
        exact (Category.comp_id (Q.map g)).symm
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
    have hZero : cokernel.desc ((Q ⋙ E).map g) (a - b) h0 = 0 := hz'.eq_of_src _ _
    rw [hZero, comp_zero] at hDesc
    exact hDesc.symm
  have he : E.map f = (E.map (e.app M).inv ≫ E.map (Q.map g)) ≫ E.map (e.app N).hom := by
    rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, hc, Iso.inv_hom_id_assoc]
  letI : IsIso (E.map (e.app M).inv) := Functor.map_isIso E _
  letI : IsIso (E.map (e.app N).hom) := Functor.map_isIso E _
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

set_option backward.isDefEq.respectTransparency false in
/-- Every local section lifts after shrinking around any chosen point
when the morphism of scheme modules is an epimorphism. -/
theorem schemeModule_epi_locally_lifts {M N : X.Modules} (f : M ⟶ N) [Epi f]
    (U : X.Opens) (t : Γ(N, U)) (x : X) (hx : x ∈ U) :
    ∃ (V : X.Opens), x ∈ V ∧ ∃ (hV : V ≤ U) (s : Γ(M, V)),
      f.app V s = N.presheaf.map (homOfLE hV).op t := by
  obtain ⟨a, ha⟩ := schemeModule_epi_surjective_stalk X f x (N.presheaf.germ U x hx t)
  obtain ⟨W, hW, b, rfl⟩ := M.presheaf.exists_germ_eq a
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply W x hW f.mapPresheaf b] at ha
  obtain ⟨V, hxV, p, q, heq⟩ := N.presheaf.germ_eq x hW hx _ _ ha
  refine ⟨V, hxV, q.le, M.presheaf.map p.op b, ?_⟩
  change f.mapPresheaf.app (op V) (M.presheaf.map p.op b) = N.presheaf.map q.op t
  rw [← ConcreteCategory.comp_apply, f.mapPresheaf.naturality, ConcreteCategory.comp_apply, heq]

end Uniruledness.AbelianCover
