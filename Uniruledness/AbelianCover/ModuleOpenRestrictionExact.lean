import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Exact restriction of scheme modules to open subschemes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

variable {X Y : Scheme.{u}}

set_option maxHeartbeats 2800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction along an open immersion preserves finite limits of scheme
modules, since its underlying presheaf is obtained by precomposition. -/
theorem moduleOpenRestriction_preservesFiniteLimits (f : X ⟶ Y) [IsOpenImmersion f] :
    PreservesFiniteLimits (Scheme.Modules.restrictFunctor f) := by
  let F := Scheme.Modules.restrictFunctor f
  let G := Scheme.Modules.toPresheaf X
  let P := Scheme.Modules.toPresheaf Y ⋙
    (Functor.whiskeringLeft X.Opensᵒᵖ Y.Opensᵒᵖ AddCommGrpCat.{u}).obj f.opensFunctor.op
  have hP : PreservesFiniteLimits P := by
    apply preservesFiniteLimits_of_evaluation P
    intro U
    let E := (evaluation Y.Opensᵒᵖ AddCommGrpCat.{u}).obj (f.opensFunctor.op.obj U)
    letI : PreservesLimits E :=
      evaluationPreservesLimits (f.opensFunctor.op.obj U)
    letI : PreservesLimits (Scheme.Modules.toPresheaf Y) := inferInstance
    change PreservesFiniteLimits (Scheme.Modules.toPresheaf Y ⋙ E)
    exact comp_preservesFiniteLimits _ _
  letI : PreservesFiniteLimits (F ⋙ G) := hP
  exact preservesFiniteLimits_of_reflects_of_preserves F G

/-- Finite-limit preservation together with the open restriction adjunction
preserves short exact sequences of scheme modules. -/
theorem moduleOpenRestriction_shortExact (f : X ⟶ Y) [IsOpenImmersion f]
    {S : ShortComplex Y.Modules} (hS : S.ShortExact) :
    (S.map (Scheme.Modules.restrictFunctor f)).ShortExact := by
  let F := Scheme.Modules.restrictFunctor f
  letI : PreservesFiniteLimits F := moduleOpenRestriction_preservesFiniteLimits f
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  have hf : Mono (F.map S.f) := inferInstance
  have hg : Epi (F.map S.g) := inferInstance
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance
      mono_f := hf
      epi_g := hg }

end Uniruledness.AbelianCover
