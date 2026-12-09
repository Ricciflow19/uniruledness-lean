import Uniruledness.AbelianCover.AffineQuasicoherentSectionLifts
import Uniruledness.AbelianCover.ModuleShortExactSections
import Uniruledness.AppendixA.ModulePullbackUnit

/-!
# Splitting extensions of the structure module using an affine cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

variable {X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- An epimorphism of quasi-coherent modules lifts sections over any open
presented by an affine spectrum. -/
theorem affineChartQuasicoherent_epi_surjective_sections {A : CommRingCat.{u}}
    (f : Spec A ⟶ X) [IsOpenImmersion f] {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (g : M ⟶ N) [Epi g] : Function.Surjective (g.app (f ''ᵁ (⊤ : (Spec A).Opens))) := by
  let F := Scheme.Modules.restrictFunctor f
  have h : Function.Surjective ((F.map g).app ⊤) := affineQuasicoherent_epi_surjective_sections (F.map g)
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- First Čech exactness of the kernel splits a quasi-coherent extension
of the structure module over a cover by affine spectra. -/
theorem affineCover_structureModule_extension_splits
    {M N : X.Modules} [N.IsQuasicoherent] [(structureModule X).IsQuasicoherent]
    (f : M ⟶ N) (g : N ⟶ structureModule X) (hfg : f ≫ g = 0)
    (hS : (ShortComplex.mk f g hfg).ShortExact)
    {ι : Type*} (A : ι → CommRingCat.{u}) (j : ∀ i, Spec (A i) ⟶ X)
    [∀ i, IsOpenImmersion (j i)]
    (hCover : (⨆ i, j i ''ᵁ (⊤ : (Spec (A i)).Opens)) = ⊤)
    (hCech : ModuleCechOneExact (fun i => j i ''ᵁ (⊤ : (Spec (A i)).Opens)) M) :
    ∃ s : structureModule X ⟶ N, s ≫ g = 𝟙 (structureModule X) := by
  let S := ShortComplex.mk f g hfg
  letI : Epi g := hS.epi_g
  have hLift : ∀ i, Function.Surjective (g.app (j i ''ᵁ (⊤ : (Spec (A i)).Opens))) :=
    fun i => affineChartQuasicoherent_epi_surjective_sections (j i) g
  have hGlobal : Function.Surjective (g.app ⊤) :=
    moduleShortExact_global_sections_surjective (S := S) hS _ hCover hCech hLift
  obtain ⟨x, hx⟩ := hGlobal (1 : Γ(X, ⊤))
  let s := globalSectionHomEquiv N x
  refine ⟨s, (globalSectionHomEquiv (structureModule X)).symm.injective ?_⟩
  change g.app ⊤ (s.app ⊤ (1 : Γ(X, ⊤))) = (1 : Γ(X, ⊤))
  have hs : s.app ⊤ (1 : Γ(X, ⊤)) = x := (globalSectionHomEquiv N).left_inv x
  rwa [hs]

end Uniruledness.AbelianCover
