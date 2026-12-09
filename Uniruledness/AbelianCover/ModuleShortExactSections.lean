import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Uniruledness.AbelianCover.ModuleCechLifting

/-!
# Kernels on sections and local-to-global lifting for short exact sequences
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Uniruledness.AppendixA

universe u

variable {X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a short exact sequence of scheme modules on an open has the
given kernel, without imposing any acyclicity on that open. -/
theorem moduleShortExact_sections_kernel {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (U : X.Opens) : Function.Injective (S.f.app U) ∧
      ∀ x : Γ(S.X₂, U), S.g.app U x = 0 → ∃ y : Γ(S.X₁, U), S.f.app U y = x := by
  let F : X.Modules ⥤ AddCommGrpCat :=
    Scheme.Modules.toPresheaf X ⋙ (evaluation _ _).obj (op U)
  letI : PreservesFiniteLimits F :=
    comp_preservesFiniteLimits (Scheme.Modules.toPresheaf X) ((evaluation _ _).obj (op U))
  letI : Mono S.f := hS.mono_f
  letI : Mono (F.map S.f) := inferInstance
  have hExact : (S.map F).Exact := hS.exact.map_of_mono_of_preservesKernel F inferInstance inferInstance
  exact ⟨(AddCommGrpCat.mono_iff_injective (F.map S.f)).mp inferInstance,
    (S.map F).ab_exact_iff.mp hExact⟩

/-- Degree-one Čech exactness of the kernel turns local section lifts of a
short exact sequence into global lifts. -/
theorem moduleShortExact_global_sections_surjective {S : ShortComplex X.Modules}
    (hS : S.ShortExact) {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (hCech : ModuleCechOneExact U S.X₁) (hLift : ∀ i, Function.Surjective (S.g.app (U i))) :
    Function.Surjective (S.g.app ⊤) := by
  intro z
  exact globalSection_lifts_of_cechOne U S.f S.g S.zero hU
    (fun W => (moduleShortExact_sections_kernel hS W).1)
    (fun W => (moduleShortExact_sections_kernel hS W).2) hCech z
    (fun i => hLift i (restrictGlobalSection S.X₃ U z i))

end Uniruledness.AbelianCover
