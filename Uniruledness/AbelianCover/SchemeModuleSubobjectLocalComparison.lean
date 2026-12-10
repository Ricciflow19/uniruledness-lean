import Uniruledness.AbelianCover.ModuleOpenRestrictionExact
import Uniruledness.AbelianCover.OpenCoverModuleHomExt

/-!
# Comparing modules inside a common ambient sheaf
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

noncomputable section

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Local isomorphisms identifying two maps with a common monomorphism
give a global isomorphism compatible with those maps. -/
def schemeModuleIsoOfLocalComparison {X : Scheme.{u}} (C : X.OpenCover)
    {M N P : X.Modules} (p : M ⟶ P) (q : N ⟶ P) [Mono q]
    (h : ∀ i, ∃ e : M.restrict (C.f i) ≅ N.restrict (C.f i),
      e.hom ≫ (Scheme.Modules.restrictFunctor (C.f i)).map q =
        (Scheme.Modules.restrictFunctor (C.f i)).map p) :
    M ≅ N := by
  let j := cokernel.π q
  have hp : p ≫ j = 0 := by
    apply schemeModule_hom_ext_openCover C
    intro i
    let F := Scheme.Modules.restrictFunctor (C.f i)
    letI : PreservesFiniteLimits F := moduleOpenRestriction_preservesFiniteLimits (C.f i)
    obtain ⟨d, hd⟩ := h i
    change F.map (p ≫ j) = F.map 0
    rw [Functor.map_comp, ← hd, Category.assoc, ← Functor.map_comp, cokernel.condition]
    simp only [Functor.map_zero, comp_zero]
  let l : M ⟶ N := Abelian.monoLift q p hp
  have hIso : IsIso l := by
    apply schemeModule_isIso_of_openCover C
    intro i
    let F := Scheme.Modules.restrictFunctor (C.f i)
    letI : PreservesFiniteLimits F := moduleOpenRestriction_preservesFiniteLimits (C.f i)
    letI : Mono (F.map q) := inferInstance
    obtain ⟨d, hd⟩ := h i
    have hl : F.map l ≫ F.map q = F.map p := by
      rw [← Functor.map_comp, Abelian.monoLift_comp]
    have he : F.map l = d.hom := (cancel_mono (F.map q)).mp (hl.trans hd.symm)
    change IsIso (F.map l)
    rw [he]
    infer_instance
  exact asIso l

end

end Uniruledness.AbelianCover
