import Uniruledness.AppendixA.ModuleGlobalFrames

/-!
# Checking agreement of module maps on an open cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two morphisms of scheme modules agree if their restrictions to
the members of an open cover agree. -/
theorem schemeModule_hom_ext_openCover {X : Scheme.{u}} (C : X.OpenCover)
    {M N : X.Modules} {f g : M ⟶ N}
    (h : ∀ i, (Scheme.Modules.restrictFunctor (C.f i)).map f =
      (Scheme.Modules.restrictFunctor (C.f i)).map g) : f = g := by
  let G : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨N.presheaf, N.isSheaf⟩
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change f.app U.unop a = g.app U.unop a
  apply TopCat.Presheaf.section_ext G U.unop
  intro x hx
  let i := C.idx x
  let j := C.f i
  letI : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (C.f i))
  let V := j ⁻¹ᵁ U.unop
  let W := j ''ᵁ V
  obtain ⟨y, hy⟩ := C.covers x
  have hyV : y ∈ V := by change j y ∈ U.unop; rwa [hy]
  have hxW : x ∈ W := ⟨y, hyV, hy⟩
  have hWU : W ≤ U.unop := by
    change j ''ᵁ (j ⁻¹ᵁ U.unop) ≤ U.unop
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact inf_le_right
  let b := M.presheaf.map (homOfLE hWU).op a
  have hfg : f.app W b = g.app W b := by
    have t := congrArg (fun ψ => ψ.app V) (h i)
    exact ConcreteCategory.congr_hom t b
  have hf : f.app W b = N.presheaf.map (homOfLE hWU).op (f.app U.unop a) :=
    ConcreteCategory.congr_hom (f.mapPresheaf.naturality (homOfLE hWU).op) a
  have hg : g.app W b = N.presheaf.map (homOfLE hWU).op (g.app U.unop a) :=
    ConcreteCategory.congr_hom (g.mapPresheaf.naturality (homOfLE hWU).op) a
  have hr := (hf.symm.trans hfg).trans hg
  exact ((G.presheaf.germ_res_apply (homOfLE hWU) x hxW (f.app U.unop a)).symm.trans
    (congrArg (fun z => G.presheaf.germ W x hxW z) hr)).trans
    (G.presheaf.germ_res_apply (homOfLE hWU) x hxW (g.app U.unop a))

end Uniruledness.AbelianCover
