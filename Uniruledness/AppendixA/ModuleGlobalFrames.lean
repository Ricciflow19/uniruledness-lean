import Uniruledness.AppendixA.ModuleSectionRestriction
import Mathlib.Topology.Sheaves.Stalks

/-!
# Global sections as maps from the structure module

A global section determines a module morphism from the structure module.
To check that this morphism is a trivialization, one can restrict it to
the members of an open cover.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} (M : X.Modules)

/-- The morphism sending the section `1` of the structure module to a global section. -/
noncomputable def globalSectionHom (x : Γ(M, ⊤)) : structureModule X ⟶ M :=
  M.unitHomEquiv.symm <| M.val.sectionsMk
    (fun U => M.presheaf.map (homOfLE (le_top : unop U ≤ ⊤)).op x) (by
      intro U V f
      change M.presheaf.map f (M.presheaf.map (homOfLE (le_top : unop U ≤ ⊤)).op x) =
        M.presheaf.map (homOfLE (le_top : unop V ≤ ⊤)).op x
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      congr 2)

theorem globalSectionHom_app_one (x : Γ(M, ⊤)) (U : X.Opens) :
    (globalSectionHom M x).app U (1 : Γ(X, U)) = M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op x := by
  change (M.unitHomEquiv (globalSectionHom M x)).val (op U) = _
  rw [globalSectionHom, Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Isomorphisms of scheme modules can be checked on an open cover. -/
theorem schemeModule_isIso_of_openCover (C : X.OpenCover) {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ i, IsIso ((Scheme.Modules.restrictFunctor (C.f i)).map φ)) : IsIso φ := by
  let M' : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf, M.isSheaf⟩
  let N' : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨N.presheaf, N.isSheaf⟩
  let ψ : M' ⟶ N' := ⟨(Scheme.Modules.toPresheaf X).map φ⟩
  let _ (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ψ.1) := by
    let i := C.idx x
    obtain ⟨y, hy⟩ := C.covers x
    let e := Scheme.Modules.restrictStalkNatIso (C.f i) y
    let F := Scheme.Modules.toPresheaf (C.X i) ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y
    let _ : IsIso ((Scheme.Modules.restrictFunctor (C.f i)).map φ) := h i
    have hcomp : IsIso (e.hom.app M ≫
        ((Scheme.Modules.toPresheaf X) ⋙ TopCat.Presheaf.stalkFunctor _ (C.f i y)).map φ) := by
      rw [← e.hom.naturality]
      change IsIso (F.map ((Scheme.Modules.restrictFunctor (C.f i)).map φ) ≫ e.hom.app N)
      infer_instance
    have hstalk : IsIso (((Scheme.Modules.toPresheaf X) ⋙
        TopCat.Presheaf.stalkFunctor _ (C.f i y)).map φ) :=
      IsIso.of_isIso_comp_left (e.hom.app M) _
    exact hy ▸ hstalk
  let _ : IsIso ψ := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso ψ
  let _ : IsIso ((Scheme.Modules.toPresheaf X).map φ) := Functor.map_isIso (TopCat.Sheaf.forget _ _) ψ
  exact isIso_of_reflects_iso φ (Scheme.Modules.toPresheaf X)

end Uniruledness.AppendixA
