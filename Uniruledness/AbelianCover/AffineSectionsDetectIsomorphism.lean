import Mathlib.AlgebraicGeometry.AffineScheme
import Uniruledness.AppendixA.ModuleGlobalFrames

/-!
# Affine sections detect scheme module isomorphisms
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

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
  letI (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map α.1) := by
    apply isIso_of_reflects_iso _ (forget AddCommGrpCat)
    refine (isIso_iff_bijective _).mpr ⟨?_, ?_⟩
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
  letI : IsIso α := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso α
  haveI : IsIso ((Scheme.Modules.toPresheaf X).map f) :=
    Functor.map_isIso (TopCat.Sheaf.forget _ _) α
  exact isIso_of_reflects_iso f (Scheme.Modules.toPresheaf X)

end Uniruledness.AbelianCover
