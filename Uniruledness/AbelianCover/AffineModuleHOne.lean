import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Uniruledness.AbelianCover.AffineQuasicoherentSectionLifts
import Uniruledness.AbelianCover.ExtOneShortExactRepresentatives
import Uniruledness.AbelianCover.ModuleHOneLiftingCriterion
import Uniruledness.AbelianCover.StructureModuleExtensions

/-!
# Affine vanishing of first derived sections from quasi-coherent extensions
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

universe u

local instance affineModuleHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules := hasExt_of_enoughInjectives X.Modules

set_option maxHeartbeats 2700000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an affine scheme, first derived sections vanish when extensions
of the structure module by the coefficient module are quasi-coherent. -/
theorem affineModuleHOne_of_extensions_quasicoherent (A : CommRingCat.{u}) (M : (Spec A).Modules)
    (hQC : ∀ (N : (Spec A).Modules) (f : M ⟶ N) (g : N ⟶ structureModule (Spec A)) (z : f ≫ g = 0),
      (ShortComplex.mk f g z).ShortExact → N.IsQuasicoherent) : Subsingleton (moduleHOne M) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨N, f, g, z, hS, hc⟩ := extOne_exists_shortExact c
  letI : N.IsQuasicoherent := hQC N f g z hS
  letI : (structureModule (Spec A)).IsQuasicoherent := structureModule_isQuasicoherent (Spec A)
  letI : Epi g := hS.epi_g
  obtain ⟨x, hx⟩ := affineQuasicoherent_epi_surjective_sections g (1 : Γ(Spec A, ⊤))
  let s := globalSectionHomEquiv N x
  have hs : s ≫ g = 𝟙 (structureModule (Spec A)) := by
    apply (globalSectionHomEquiv (structureModule (Spec A))).symm.injective
    let one : Γ(Spec A, ⊤) := 1
    change g.app ⊤ (s.app ⊤ one) = (𝟙 (structureModule (Spec A))).app ⊤ one
    have hsOne : s.app ⊤ one = x := (globalSectionHomEquiv N).left_inv x
    rw [hsOne]
    exact hx
  exact hc.symm.trans (extOne_shortExact_eq_zero_of_section hS s hs)

end Uniruledness.AbelianCover
