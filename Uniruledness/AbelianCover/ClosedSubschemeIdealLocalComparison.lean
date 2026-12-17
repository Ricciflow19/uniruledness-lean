import Uniruledness.AbelianCover.ClosedSubschemeIdealModule
import Uniruledness.AbelianCover.ModuleOpenRestrictionExact
import Uniruledness.AbelianCover.OpenCoverModuleHomExt

/-!
# Identifying a defining ideal from its local frames
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- If the framed scalars of two maps to the structure module differ
by a unit, an isomorphism of their sources identifies the maps. -/
theorem structureModuleMaps_isoOf_associated {X : Scheme.{u}} {M N : X.Modules}
    (p : M ⟶ structureModule X) (q : N ⟶ structureModule X)
    (e : M ≅ structureModule X) (d : N ≅ structureModule X)
    (h : Associated (structureModuleHomScalar X (d.inv ≫ q))
      (structureModuleHomScalar X (e.inv ≫ p))) :
    ∃ b : M ≅ N, b.hom ≫ q = p := by
  obtain ⟨u, hu⟩ := h
  let a := structureModuleIsoOfUnit X u
  let b := e ≪≫ a ≪≫ d.symm
  refine ⟨b, ?_⟩
  apply (cancel_epi e.inv).mp
  change e.inv ≫ (e.hom ≫ a.hom ≫ d.inv) ≫ q = e.inv ≫ p
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  apply structureModuleHomScalar_injective X
  rw [structureModuleHomScalar_comp]
  change structureModuleHomScalar X (structureModuleMultiply X (u : Γ(X, ⊤))) *
    structureModuleHomScalar X (d.inv ≫ q) = structureModuleHomScalar X (e.inv ≫ p)
  rw [structureModuleHomScalar_multiply, mul_comm]
  exact hu

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A map into the structure module is the defining ideal inclusion
if it is identified with that inclusion on an open cover. -/
def closedSubschemeIdealIsoOfOpenCover {X : Scheme.{u}} (C : X.OpenCover) (I : X.IdealSheafData)
    {M : X.Modules} (p : M ⟶ structureModule X)
    (h : ∀ i, ∃ e : M.restrict (C.f i) ≅ (closedSubschemeIdealModule I).restrict (C.f i),
      e.hom ≫ (Scheme.Modules.restrictFunctor (C.f i)).map
        (kernel.ι (pushforwardUnitMap I.subschemeι)) = (Scheme.Modules.restrictFunctor (C.f i)).map p) :
    M ≅ closedSubschemeIdealModule I := by
  let j := pushforwardUnitMap I.subschemeι
  let q := kernel.ι j
  have hp : p ≫ j = 0 := by
    apply schemeModule_hom_ext_openCover C
    intro i
    let F := Scheme.Modules.restrictFunctor (C.f i)
    letI : PreservesFiniteLimits F := moduleOpenRestriction_preservesFiniteLimits (C.f i)
    obtain ⟨d, hd⟩ := h i
    change F.map (p ≫ j) = F.map 0
    rw [Functor.map_comp, ← hd, Category.assoc, ← Functor.map_comp, kernel.condition]
    simp only [Functor.map_zero, comp_zero]
  let l : M ⟶ closedSubschemeIdealModule I := kernel.lift j p hp
  have hIso : IsIso l := by
    apply schemeModule_isIso_of_openCover C
    intro i
    let F := Scheme.Modules.restrictFunctor (C.f i)
    letI : PreservesFiniteLimits F := moduleOpenRestriction_preservesFiniteLimits (C.f i)
    letI : Mono (F.map q) := inferInstance
    obtain ⟨d, hd⟩ := h i
    have hl : F.map l ≫ F.map q = F.map p := by
      rw [← Functor.map_comp, kernel.lift_ι]
    have hd' : F.map l = d.hom := (cancel_mono (F.map q)).mp (hl.trans hd.symm)
    change IsIso (F.map l)
    rw [hd']
    infer_instance
  exact asIso l

end

end Uniruledness.AbelianCover
