import Uniruledness.AbelianCover.AffineAcyclicKernelSectionLift
import Uniruledness.AbelianCover.CotangentCechFamilyDecomposition
import Uniruledness.AbelianCover.FlasqueModuleCechVanishing
import Uniruledness.AbelianCover.InjectiveModuleSectionRestrictions
import Uniruledness.AbelianCover.ModuleHOneGlobalCokernel
import Uniruledness.AbelianCover.SchemeModuleCechGlobalSections

/-!
# First Čech cohomology equals first derived sections on an affine cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
  Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

variable {Index : Type} [DecidableEq Index] [Fintype Index]
local instance affineCechDerivedHasExt (Y : Scheme.{u}) : HasExt.{u} Y.Modules :=
  hasExt_of_enoughInjectives Y.Modules

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an affine cover, the coefficient-linear first Čech group of a
quasi-coherent module is its first derived global section group. -/
def affineCoverCechDerivedHOneEquiv (M : X.Modules) [M.IsQuasicoherent]
    (U : Index → X.Opens) (hAffine : ∀ i, IsAffineOpen (U i)) (hCover : iSup U = ⊤) :
    letI := schemeModuleGroundLinear K f
    ModulePresheafCechHOne (schemeModuleGroundPresheaf K f M) U ≃ₗ[K] moduleHOne M := by
  letI := schemeModuleGroundLinear K f
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  have hMiddle : ModuleCechOneExact U S.X₂ :=
    moduleCechOneExact_of_surjective_restrictions U S.X₂
      (fun h => injectiveSchemeModule_restrict_surjective X S.X₂ h)
  have hLift (i : Index) : Function.Surjective (S.g.app (({i} : Finset Index).inf U)) := by
    let j := (hAffine i).fromSpec
    have hA : j ''ᵁ (⊤ : (Spec Γ(X, U i)).Opens) = U i := by
      rw [Scheme.Hom.image_top_eq_opensRange]
      exact (hAffine i).opensRange_fromSpec
    rw [Finset.inf_singleton, ← hA]
    exact moduleShortExact_affine_sections_surjective_of_quasicoherentKernel hS j
  let E₂ := schemeModuleCechGlobalSectionsEquiv K f S.X₂ U hCover
  let E₃ := schemeModuleCechGlobalSectionsEquiv K f S.X₃ U hCover
  let g := ((schemeModuleGroundPresheafMap K f S.g).app (op ⊤)).hom
  let J := schemeModuleCechZeroCyclesMap K f U S.g
  have hRange : g.range.map E₃.toLinearMap = J.range := by
    ext y
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨E₂ v, (schemeModuleCechGlobalSectionsEquiv_natural K f U S.g hCover v).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨g (E₂.symm v), ⟨_, rfl⟩, ?_⟩
      change E₃ (g (E₂.symm v)) = J v
      rw [show E₃ (g (E₂.symm v)) = J (E₂ (E₂.symm v)) from
        schemeModuleCechGlobalSectionsEquiv_natural K f U S.g hCover _, LinearEquiv.apply_symm_apply]
  let E := Submodule.Quotient.equiv _ _ E₃ hRange
  let Cech := schemeModuleCechHOneEquivOfAcyclicMiddle K f U hS hMiddle hLift
  exact Cech.symm.trans (E.symm.trans (moduleHOneGlobalCokernelEquiv K f hS))

end

end Uniruledness.AbelianCover
