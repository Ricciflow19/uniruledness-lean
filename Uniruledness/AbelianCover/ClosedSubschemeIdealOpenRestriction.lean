import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Uniruledness.AbelianCover.AffineSectionsDetectIsomorphism
import Uniruledness.AbelianCover.ClosedSubschemeIdealModuleFrames

/-!
# Open restriction of the module of a defining ideal
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (I : Y.IdealSheafData)

private def restrictedIdealInclusion :
    (closedSubschemeIdealModule I).restrict f ⟶ structureModule X :=
  (Scheme.Modules.restrictFunctor f).map (kernel.ι (pushforwardUnitMap I.subschemeι)) ≫
    (Scheme.Modules.restrictUnitIso f).hom

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedIdealInclusion_apply (U : X.Opens)
    (x : Γ((closedSubschemeIdealModule I).restrict f, U)) :
    (restrictedIdealInclusion f I).app U x =
      (f.appIso U).hom ((kernel.ι (pushforwardUnitMap I.subschemeι)).app (f ''ᵁ U)
        (((closedSubschemeIdealModule I).restrictAppIso f U).hom x)) := by
  rw [restrictedIdealInclusion, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedIdealInclusion_mem (U : X.affineOpens)
    (x : Γ((closedSubschemeIdealModule I).restrict f, U.val)) :
    let a : Γ(X, U.val) := (restrictedIdealInclusion f I).app U.val x
    a ∈ (I.comap f).ideal U := by
  let a : Γ(X, U.val) := (restrictedIdealInclusion f I).app U.val x
  change a ∈ (I.comap f).ideal U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap]
  let V : Y.affineOpens := ⟨f ''ᵁ U.val, U.2.image_of_isOpenImmersion f⟩
  change (f.appIso U.val).inv ((restrictedIdealInclusion f I).app U.val x) ∈ I.ideal V
  rw [restrictedIdealInclusion_apply, (f.appIso U.val).hom_inv_id_apply]
  change (kernel.ι (pushforwardUnitMap I.subschemeι)).app V.val _ ∈ I.ideal V
  rw [← closedSubschemeIdealModuleSections_val I V]
  exact Subtype.property _

private def restrictedIdealInclusionSections (U : X.affineOpens)
    (x : Γ((closedSubschemeIdealModule I).restrict f, U.val)) : (I.comap f).ideal U :=
  ⟨(restrictedIdealInclusion f I).app U.val x, restrictedIdealInclusion_mem f I U x⟩

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem restrictedIdealInclusion_sections (U : X.affineOpens) :
    Function.Bijective (restrictedIdealInclusionSections f I U) := by
  let M := closedSubschemeIdealModule I
  let V : Y.affineOpens := ⟨f ''ᵁ U.val, U.2.image_of_isOpenImmersion f⟩
  let E := M.restrictAppIso f U.val
  let C := closedSubschemeIdealModuleSections I V
  let e := f.appIso U.val
  constructor
  · intro x y hxy
    have h := congrArg (fun z : (I.comap f).ideal U => z.val) hxy
    change (restrictedIdealInclusion f I).app U.val x = (restrictedIdealInclusion f I).app U.val y at h
    rw [restrictedIdealInclusion_apply, restrictedIdealInclusion_apply] at h
    have h' := (ConcreteCategory.bijective_of_isIso e.hom).injective h
    change (kernel.ι (pushforwardUnitMap I.subschemeι)).app V.val (E.hom x) =
      (kernel.ι (pushforwardUnitMap I.subschemeι)).app V.val (E.hom y) at h'
    simp only [← closedSubschemeIdealModuleSections_val I V] at h'
    exact (ConcreteCategory.bijective_of_isIso E.hom).injective (C.injective (Subtype.ext h'))
  · intro y
    have hy : e.inv y.val ∈ I.ideal V := by
      exact (congrArg (fun J : Ideal Γ(X, U.val) => y.val ∈ J)
        (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I f U)).mp y.property
    let z := C.symm ⟨e.inv y.val, hy⟩
    refine ⟨E.inv z, Subtype.ext ?_⟩
    change (restrictedIdealInclusion f I).app U.val (E.inv z) = y.val
    rw [restrictedIdealInclusion_apply]
    change e.hom ((kernel.ι (pushforwardUnitMap I.subschemeι)).app V.val (E.hom (E.inv z))) = _
    rw [E.inv_hom_id_apply, ← closedSubschemeIdealModuleSections_val I V]
    have hz : C z = ⟨e.inv y.val, hy⟩ := C.apply_symm_apply _
    rw [show (closedSubschemeIdealModuleSections I V z).val = e.inv y.val from congrArg Subtype.val hz,
      e.inv_hom_id_apply]

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting the module of a defining ideal to an open subscheme gives
the module of the scheme-theoretic pullback ideal. -/
def closedSubschemeIdealModuleRestrictIso :
    (closedSubschemeIdealModule I).restrict f ≅ closedSubschemeIdealModule (I.comap f) := by
  let M := (closedSubschemeIdealModule I).restrict f
  let J := I.comap f
  let j := pushforwardUnitMap J.subschemeι
  let α := restrictedIdealInclusion f I
  have hZero : α ≫ j = 0 := by
    apply schemeModule_hom_ext_affine_sections
    intro U x
    have h : J.subschemeι.app U.val (α.app U.val x) = 0 := by
      rw [← RingHom.mem_ker, J.ker_subschemeι_app U]
      exact restrictedIdealInclusion_mem f I U x
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.Hom.zero_app]
    exact (pushforwardUnitMap_app J.subschemeι U.val (α.app U.val x)).trans h
  let l : M ⟶ closedSubschemeIdealModule J := kernel.lift j α hZero
  have hIso : IsIso l := by
    apply schemeModule_isIso_of_affine_sections
    intro U _
    let E := closedSubschemeIdealModuleSections J U
    have hValue (x : Γ(M, U.val)) : (E (l.app U.val x)).val = α.app U.val x := by
      change (closedSubschemeIdealModuleSections J U (l.app U.val x)).val = _
      rw [closedSubschemeIdealModuleSections_val]
      exact ConcreteCategory.congr_hom (congrArg (fun a => a.app U.val) (kernel.lift_ι j α hZero)) x
    have hEq : Function.Bijective (fun x : Γ(M, U.val) => E (l.app U.val x)) := by
      rw [show (fun x : Γ(M, U.val) => E (l.app U.val x)) = restrictedIdealInclusionSections f I U from
        funext fun x => Subtype.ext (hValue x)]
      exact restrictedIdealInclusion_sections f I U
    constructor
    · intro x y h
      exact hEq.injective (congrArg E h)
    · intro y
      obtain ⟨x, hx⟩ := hEq.surjective (E y)
      exact ⟨x, E.injective hx⟩
  exact asIso l

set_option backward.isDefEq.respectTransparency false in
/-- The open restriction comparison respects the inclusions into the
structure modules. -/
theorem closedSubschemeIdealModuleRestrictIso_hom_ι :
    (closedSubschemeIdealModuleRestrictIso f I).hom ≫
      kernel.ι (pushforwardUnitMap (I.comap f).subschemeι) =
      (Scheme.Modules.restrictFunctor f).map (kernel.ι (pushforwardUnitMap I.subschemeι)) ≫
        (Scheme.Modules.restrictUnitIso f).hom := by
  simp only [closedSubschemeIdealModuleRestrictIso, asIso_hom, kernel.lift_ι, restrictedIdealInclusion]

end

end Uniruledness.AbelianCover
