import Uniruledness.AbelianCover.AffineQuasicoherentModuleHOne
import Uniruledness.AbelianCover.ModuleOpenRestrictionExact

/-!
# Local sections lift when the kernel is affine and quasi-coherent
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

universe u

noncomputable section

variable {X : Scheme.{u}}

local instance acyclicKernelModuleHasExt (Y : Scheme.{u}) : HasExt.{u} Y.Modules :=
  hasExt_of_enoughInjectives Y.Modules

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A short exact sequence with an acyclic kernel is surjective on
global sections, independently of the middle and right modules. -/
theorem moduleShortExact_global_sections_surjective_of_acyclicKernel {S : ShortComplex X.Modules}
    (hS : S.ShortExact) [Subsingleton (moduleHOne S.X₁)] :
    Function.Surjective (S.g.app ⊤) := by
  intro x
  let P := structureModule X
  let z := globalSectionHomEquiv S.X₃ x
  have hZero : (Ext.mk₀ z).comp hS.extClass (show 0 + 1 = 1 from rfl) = 0 :=
    Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ P hS (Ext.mk₀ z) rfl hZero
  obtain ⟨q, rfl⟩ := (Ext.mk₀_bijective P S.X₂).surjective y
  have hq : q ≫ S.g = z := by
    apply (Ext.mk₀_bijective P S.X₃).injective
    simpa only [Ext.mk₀_comp_mk₀] using hy
  refine ⟨q.app ⊤ (1 : Γ(X, ⊤)), ?_⟩
  change (q ≫ S.g).app ⊤ (1 : Γ(X, ⊤)) = x
  rw [hq]
  exact (globalSectionHomEquiv S.X₃).left_inv x

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an affine spectrum in a scheme, a quasi-coherent kernel
suffices to lift sections of the quotient of a short exact sequence. -/
theorem moduleShortExact_affine_sections_surjective_of_quasicoherentKernel
    {S : ShortComplex X.Modules} (hS : S.ShortExact) [S.X₁.IsQuasicoherent]
    {A : CommRingCat.{u}} (j : Spec A ⟶ X) [IsOpenImmersion j] :
    Function.Surjective (S.g.app (j ''ᵁ (⊤ : (Spec A).Opens))) := by
  let F := Scheme.Modules.restrictFunctor j
  let T := S.map F
  letI : T.X₁.IsQuasicoherent := inferInstanceAs ((F.obj S.X₁).IsQuasicoherent)
  letI : Subsingleton (moduleHOne T.X₁) := affineQuasicoherent_moduleHOne_subsingleton A T.X₁
  have h : Function.Surjective (T.g.app ⊤) :=
    moduleShortExact_global_sections_surjective_of_acyclicKernel (moduleOpenRestriction_shortExact j hS)
  exact h

end

end Uniruledness.AbelianCover
