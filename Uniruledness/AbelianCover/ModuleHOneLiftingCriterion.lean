import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Uniruledness.AppendixA.ModulePullbackUnit

/-!
# First derived global sections of a scheme module
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

universe u w

variable {X : Scheme.{u}} [HasExt.{w} X.Modules]

/-- First cohomology computed as the first derived functor of sections in
the category of `𝒪_X`-modules. -/
abbrev moduleHOne (M : X.Modules) := Ext (structureModule X) M 1

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- If global sections lift across a short exact sequence whose middle
term is acyclic in degree one, the kernel has vanishing first cohomology. -/
theorem moduleHOne_subsingleton_of_globalSection_lifts {S : ShortComplex X.Modules}
    (hS : S.ShortExact) [Subsingleton (moduleHOne S.X₂)]
    (hLift : Function.Surjective (S.g.app ⊤)) : Subsingleton (moduleHOne S.X₁) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₁ (structureModule X) hS x
    (Subsingleton.elim _ _) (n₀ := 0) rfl
  obtain ⟨f, hf⟩ := (Ext.mk₀_bijective (structureModule X) S.X₃).surjective a
  obtain ⟨y, hy⟩ := hLift (f.app ⊤ (1 : Γ(X, ⊤)))
  let g := globalSectionHomEquiv S.X₂ y
  have hg : g ≫ S.g = f := by
    apply (globalSectionHomEquiv S.X₃).symm.injective
    change S.g.app ⊤ (g.app ⊤ (1 : Γ(X, ⊤))) = f.app ⊤ (1 : Γ(X, ⊤))
    have hg₁ : g.app ⊤ (1 : Γ(X, ⊤)) = y := (globalSectionHomEquiv S.X₂).left_inv y
    rwa [hg₁]
  rw [← ha, ← hf, ← hg]
  simp only [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, ShortComplex.ShortExact.comp_extClass,
    Ext.comp_zero]

end Uniruledness.AbelianCover
