import Uniruledness.AbelianCover.ClosedSubschemeIdealModule

/-!
# Restriction of locally principal defining ideal frames
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable {X : Scheme.{u}} (I : X.IdealSheafData)

set_option backward.isDefEq.respectTransparency false in
theorem closedSubschemeIdealModuleSections_val (U : X.affineOpens)
    (x : Γ(closedSubschemeIdealModule I, U.val)) :
    (closedSubschemeIdealModuleSections I U x).val =
      (kernel.ι (pushforwardUnitMap I.subschemeι)).app U.val x :=
  rfl

/-- A local equation of the closed subscheme regarded as a section of
its defining ideal module. -/
def closedSubschemeIdealModuleEquation (U : X.affineOpens)
    (r : Γ(X, U.val)) (hr : r ∈ I.ideal U) :
    Γ(closedSubschemeIdealModule I, U.val) :=
  (closedSubschemeIdealModuleSections I U).symm ⟨r, hr⟩

theorem closedSubschemeIdealModuleEquation_val (U : X.affineOpens)
    (r : Γ(X, U.val)) (hr : r ∈ I.ideal U) :
    (kernel.ι (pushforwardUnitMap I.subschemeι)).app U.val
      (closedSubschemeIdealModuleEquation I U r hr) = r := by
  rw [← closedSubschemeIdealModuleSections_val I U]
  exact congrArg Subtype.val ((closedSubschemeIdealModuleSections I U).apply_symm_apply ⟨r, hr⟩)

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The transition of local equation sections is the same as the
transition of their functions in the structure sheaf. -/
theorem closedSubschemeIdealModuleEquation_restrict {U V : X.affineOpens}
    (i : op U.val ⟶ op V.val) (r : Γ(X, U.val)) (s : Γ(X, V.val))
    (hr : r ∈ I.ideal U) (hs : s ∈ I.ideal V)
    (a : Γ(X, V.val)) (h : X.presheaf.map i r = a * s) :
    (closedSubschemeIdealModule I).presheaf.map i (closedSubschemeIdealModuleEquation I U r hr) =
      a • closedSubschemeIdealModuleEquation I V s hs := by
  let j := kernel.ι (pushforwardUnitMap I.subschemeι)
  let x := closedSubschemeIdealModuleEquation I U r hr
  let y := closedSubschemeIdealModuleEquation I V s hs
  have hx : j.app U.val x = r := closedSubschemeIdealModuleEquation_val I U r hr
  have hy : j.app V.val y = s := closedSubschemeIdealModuleEquation_val I V s hs
  apply (closedSubschemeIdealModuleSections I V).injective
  apply Subtype.ext
  rw [closedSubschemeIdealModuleSections_val, closedSubschemeIdealModuleSections_val]
  change j.app V.val ((closedSubschemeIdealModule I).presheaf.map i x) = j.app V.val (a • y)
  calc
    _ = X.presheaf.map i (j.app U.val x) :=
      ConcreteCategory.congr_hom (j.mapPresheaf.naturality i) x
    _ = a * s := by rw [hx, h]
    _ = _ := by
      rw [Scheme.Modules.Hom.app_smul, hy]
      rfl

end

end Uniruledness.AbelianCover
