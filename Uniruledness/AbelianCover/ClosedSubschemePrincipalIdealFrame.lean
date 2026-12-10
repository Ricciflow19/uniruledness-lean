import Mathlib.AlgebraicGeometry.FunctionField
import Uniruledness.AbelianCover.AffineSectionsDetectIsomorphism
import Uniruledness.AbelianCover.ClosedSubschemeIdealModuleFrames

/-!
# The module of a regular principal ideal on an affine integral scheme
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable {X : Scheme.{u}} [IsAffine X] [IsIntegral X]

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonzero equation generating a closed subscheme's ideal on an
affine integral scheme gives a trivialization of its defining ideal
module. The map sends one to that equation. -/
theorem closedSubschemePrincipalIdeal_isIso (I : X.IdealSheafData)
    (r : Γ(X, ⊤)) (hR : I.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {r}) (hr : r ≠ 0) :
    let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
    let hMem : r ∈ I.ideal U := by rw [hR]; exact Ideal.subset_span (Set.mem_singleton r)
    IsIso (globalSectionHom (closedSubschemeIdealModule I)
      (closedSubschemeIdealModuleEquation I U r hMem)) := by
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  let M := closedSubschemeIdealModule I
  let hMem : r ∈ I.ideal U := by rw [hR]; exact Ideal.subset_span (Set.mem_singleton r)
  let x := closedSubschemeIdealModuleEquation I U r hMem
  let f := globalSectionHom M x
  change IsIso f
  apply schemeModule_isIso_of_affine_sections
  intro V hV
  letI : Nonempty V.val := hV
  let i : op U.val ⟶ op V.val := (homOfLE (le_top : V.val ≤ ⊤)).op
  let s := X.presheaf.map i r
  have hS : I.ideal V = Ideal.span {s} := by
    change I.ideal V = Ideal.span {X.presheaf.map i r}
    rw [← I.map_ideal' i, hR, Ideal.map_span, Set.image_singleton]
  have hNonzero : s ≠ 0 := by
    intro hs
    apply hr
    apply X.germToFunctionField_injective ⊤
    have hc : X.presheaf.map i ≫ X.germToFunctionField V.val = X.germToFunctionField ⊤ :=
      X.presheaf.germ_res _ _ _
    have hs' := ConcreteCategory.congr_hom hc r
    rw [ConcreteCategory.comp_apply] at hs'
    change X.germToFunctionField V.val s = X.germToFunctionField ⊤ r at hs'
    simp only [← hs', hs, map_zero]
  have hsMem : s ∈ I.ideal V := by rw [hS]; exact Ideal.subset_span (Set.mem_singleton s)
  let y := closedSubschemeIdealModuleEquation I V s hsMem
  have hOne : f.app V.val (1 : Γ(X, V.val)) = y := by
    change (globalSectionHom M x).app V.val (1 : Γ(X, V.val)) = y
    rw [globalSectionHom_app_one]
    exact (closedSubschemeIdealModuleEquation_restrict I i r s hMem hsMem 1
      (one_mul s).symm).trans (one_smul _ _)
  let e := closedSubschemeIdealModuleSections I V
  have hValue (a : Γ(X, V.val)) : (e (f.app V.val a)).val = a * s := by
    have ha : f.app V.val a = a • f.app V.val (1 : Γ(X, V.val)) := by
      have h := Scheme.Modules.Hom.app_smul f a (1 : Γ(X, V.val))
      change f.app V.val (a * (1 : Γ(X, V.val))) = _ at h
      simpa only [mul_one] using h
    have hy : (e y).val = s := by
      change (closedSubschemeIdealModuleSections I V y).val = s
      rw [closedSubschemeIdealModuleSections_val]
      exact closedSubschemeIdealModuleEquation_val I V s hsMem
    rw [ha, hOne, map_smul]
    change a * (e y).val = a * s
    rw [hy]
  change Function.Bijective (fun a : Γ(X, V.val) => f.app V.val a)
  constructor
  · intro a b hab
    have hab' : f.app V.val a = f.app V.val b := hab
    apply mul_right_cancel₀ hNonzero
    exact (hValue a).symm.trans ((congrArg (fun z => (e z).val) hab').trans (hValue b))
  · intro z
    have hz : (e z).val ∈ Ideal.span {s} :=
      (congrArg (fun J : Ideal Γ(X, V.val) => (e z).val ∈ J) hS).mp (e z).property
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hz
    refine ⟨a, e.injective (Subtype.ext ?_)⟩
    exact (hValue a).trans ((mul_comm a s).trans ha.symm)

end

end Uniruledness.AbelianCover
