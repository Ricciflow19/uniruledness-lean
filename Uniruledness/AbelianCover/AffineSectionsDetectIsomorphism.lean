import Mathlib.AlgebraicGeometry.AffineScheme
import Uniruledness.AppendixA.ModuleGlobalFrames

/-!
# Affine sections detect scheme module isomorphisms
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A morphism of scheme modules is determined by its affine section maps. -/
theorem schemeModule_hom_ext_affine_sections {X : Scheme.{u}} {M N : X.Modules}
    {f g : M ⟶ N} (h : ∀ (U : X.affineOpens) (x : Γ(M, U.val)),
      f.app U.val x = g.app U.val x) : f = g := by
  let G : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨N.presheaf, N.isSheaf⟩
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change f.app U.unop x = g.app U.unop x
  apply TopCat.Presheaf.section_ext G U.unop
  intro z hz
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hz U.unop.2
  let i : U ⟶ op V := (homOfLE hVU).op
  have hf : f.app V (M.presheaf.map i x) = N.presheaf.map i (f.app U.unop x) :=
    ConcreteCategory.congr_hom (f.mapPresheaf.naturality i) x
  have hg : g.app V (M.presheaf.map i x) = N.presheaf.map i (g.app U.unop x) :=
    ConcreteCategory.congr_hom (g.mapPresheaf.naturality i) x
  have hh := (hf.symm.trans (h ⟨V, hV⟩ (M.presheaf.map i x))).trans hg
  exact ((G.presheaf.germ_res_apply (homOfLE hVU) z hzV (f.app U.unop x)).symm.trans
    (congrArg (fun t => G.presheaf.germ V z hzV t) hh)).trans
    (G.presheaf.germ_res_apply (homOfLE hVU) z hzV (g.app U.unop x))

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A morphism of scheme modules is an isomorphism if it is bijective
on the sections of all nonempty affine opens. -/
theorem schemeModule_isIso_of_affine_sections {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ (U : X.affineOpens), Nonempty U.val → Function.Bijective (f.app U.val)) :
    IsIso f := by
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf, M.isSheaf⟩
  let G : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨N.presheaf, N.isSheaf⟩
  let α : F ⟶ G := ⟨(Scheme.Modules.toPresheaf X).map f⟩
  have hBij (x : X) : Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map α.1) := by
    constructor
    · intro s t hst
      obtain ⟨U, hxU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf s
      obtain ⟨V, hxV, b, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf t
      change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map α.1
          (F.presheaf.germ U x hxU a) =
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map α.1
          (F.presheaf.germ V x hxV b) at hst
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply] at hst
      obtain ⟨W, hxW, hW, hWU, hWV, e⟩ :=
        TopCat.Presheaf.germ_eq_of_isBasis X.isBasis_affineOpens G.presheaf x hxU hxV hst
      have hinj : Function.Injective (α.1.app (op W)) := (h ⟨W, hW⟩ ⟨⟨x, hxW⟩⟩).injective
      simp only [← α.1.naturality_apply, hinj.eq_iff] at e
      simpa only [TopCat.Presheaf.germ_res_apply'] using
        congrArg (fun z => F.presheaf.germ W x hxW z) e
    · intro s
      obtain ⟨U, hxU, hU, b, rfl⟩ :=
        TopCat.Presheaf.exists_mem_germ_eq_of_isBasis X.isBasis_affineOpens G.presheaf x s
      obtain ⟨a, ha⟩ := (h ⟨U, hU⟩ ⟨⟨x, hxU⟩⟩).surjective b
      refine ⟨F.presheaf.germ U x hxU a, ?_⟩
      change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map α.1
          (F.presheaf.germ U x hxU a) = G.presheaf.germ U x hxU b
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
      exact congrArg (fun z => G.presheaf.germ U x hxU z) ha
  letI (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map α.1) := by
    let t := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map α.1
    letI : IsIso ((forget AddCommGrpCat.{u}).map t) := (isIso_iff_bijective _).mpr (hBij x)
    exact isIso_of_reflects_iso t (forget AddCommGrpCat.{u})
  letI : IsIso α := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso α
  haveI : IsIso ((Scheme.Modules.toPresheaf X).map f) :=
    Functor.map_isIso (TopCat.Sheaf.forget _ _) α
  exact isIso_of_reflects_iso f (Scheme.Modules.toPresheaf X)

end Uniruledness.AbelianCover
