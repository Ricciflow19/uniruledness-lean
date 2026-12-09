import Uniruledness.AbelianCover.AffineCoverSplitting
import Uniruledness.AbelianCover.ExtOneShortExactRepresentatives
import Uniruledness.AbelianCover.ModuleHOneLiftingCriterion

/-!
# First derived sections from a Čech-exact affine cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

universe u w

variable {X : Scheme.{u}} [HasExt.{w} X.Modules] [EnoughInjectives X.Modules]

set_option backward.isDefEq.respectTransparency false in
/-- A Čech-exact affine cover gives vanishing of first derived sections
when extensions of the structure module by the given module are quasi-coherent. -/
theorem moduleHOne_subsingleton_of_affineCover (M : X.Modules) [(structureModule X).IsQuasicoherent]
    (hQC : ∀ (N : X.Modules) (f : M ⟶ N) (g : N ⟶ structureModule X) (hfg : f ≫ g = 0),
      (ShortComplex.mk f g hfg).ShortExact → N.IsQuasicoherent)
    {ι : Type*} (A : ι → CommRingCat.{u}) (j : ∀ i, Spec (A i) ⟶ X)
    [∀ i, IsOpenImmersion (j i)]
    (hCover : (⨆ i, j i ''ᵁ (⊤ : (Spec (A i)).Opens)) = ⊤)
    (hCech : ModuleCechOneExact (fun i => j i ''ᵁ (⊤ : (Spec (A i)).Opens)) M) :
    Subsingleton (moduleHOne M) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨N, f, g, hfg, hS, hx⟩ := extOne_exists_shortExact x
  letI : N.IsQuasicoherent := hQC N f g hfg hS
  obtain ⟨s, hs⟩ := affineCover_structureModule_extension_splits f g hfg hS A j hCover hCech
  exact hx.symm.trans (extOne_shortExact_eq_zero_of_section hS s hs)

end Uniruledness.AbelianCover
