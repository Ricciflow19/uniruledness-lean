import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Sections of products and kernels of scheme modules

Evaluation on an open set preserves limits. In particular a section of a
product is a tuple and a section of a kernel is a section mapping to zero.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u
variable {X : Scheme.{u}} (U : X.Opens)

private noncomputable def evaluateModuleSections : X.Modules ⥤ Type u :=
  Scheme.Modules.toPresheaf X ⋙ (evaluation _ AddCommGrpCat.{u}).obj (op U) ⋙ forget AddCommGrpCat.{u}

private instance : PreservesLimitsOfSize.{0, 0} (evaluateModuleSections U) := by
  let F := Scheme.Modules.toPresheaf X
  let G := (evaluation X.Opensᵒᵖ AddCommGrpCat.{u}).obj (op U)
  let H := forget AddCommGrpCat.{u}
  let _ : PreservesLimitsOfSize.{u, u} F := inferInstanceAs (PreservesLimits (Scheme.Modules.toPresheaf X))
  let _ : PreservesLimitsOfSize.{u, u} G := evaluationPreservesLimits (op U)
  let _ : PreservesLimitsOfSize.{u, u} H := AddCommGrpCat.forget_preservesLimits
  let _ : PreservesLimitsOfSize.{0, 0} F := preservesSmallestLimits_of_preservesLimits F
  let _ : PreservesLimitsOfSize.{0, 0} G := preservesSmallestLimits_of_preservesLimits G
  let _ : PreservesLimitsOfSize.{0, 0} H := preservesSmallestLimits_of_preservesLimits H
  exact comp_preservesLimits F (G ⋙ H)

/-- Sections of a product of modules are tuples of sections. -/
noncomputable def moduleSectionsProductEquiv {ι : Type} (P : ι → X.Modules) :
    Γ(∏ᶜ P, U) ≃ (∀ i, Γ(P i, U)) :=
  (PreservesProduct.iso (evaluateModuleSections U) P ≪≫
    Types.productIso (fun i => (evaluateModuleSections U).obj (P i))).toEquiv

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem moduleSectionsProductEquiv_apply {ι : Type} (P : ι → X.Modules) (x : Γ(∏ᶜ P, U)) (i : ι) :
    moduleSectionsProductEquiv U P x i = (Pi.π P i).app U x := by
  let F := evaluateModuleSections U
  have h : (PreservesProduct.iso F P).hom ≫ (Types.productIso (fun j => F.obj (P j))).hom ≫
      (↾fun a => a i) = F.map (Pi.π P i) := by
    rw [Types.productIso_hom_comp_eval, PreservesProduct.iso_hom, piComparison_comp_π]
  exact congrArg (fun a : F.obj (∏ᶜ P) ⟶ F.obj (P i) => a x) h

/-- Sections of the kernel are exactly the sections annihilated by the map. -/
noncomputable def moduleSectionsKernelEquiv {M N : X.Modules} (φ : M ⟶ N) :
    Γ(kernel φ, U) ≃ {x : Γ(M, U) // φ.app U x = 0} :=
  (PreservesEqualizer.iso (evaluateModuleSections U) φ 0 ≪≫
    Types.equalizerIso ((evaluateModuleSections U).map φ) ((evaluateModuleSections U).map 0)).toEquiv

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem moduleSectionsKernelEquiv_apply {M N : X.Modules} (φ : M ⟶ N) (x : Γ(kernel φ, U)) :
    (moduleSectionsKernelEquiv U φ x).val = (kernel.ι φ).app U x := by
  let F := evaluateModuleSections U
  have h : (PreservesEqualizer.iso F φ 0).hom ≫ (Types.equalizerIso (F.map φ) (F.map 0)).hom ≫
      (↾Subtype.val) = F.map (equalizer.ι φ 0) := by
    rw [Types.equalizerIso_hom_comp_subtype, PreservesEqualizer.iso_hom, equalizerComparison_comp_π]
  exact congrArg (fun a : F.obj (kernel φ) ⟶ F.obj M => a x) h

end Uniruledness.AppendixA
