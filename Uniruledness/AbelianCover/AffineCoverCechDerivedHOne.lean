import Uniruledness.AbelianCover.AffineAcyclicKernelSectionLift
import Uniruledness.AbelianCover.CotangentCechFamilyDecomposition
import Uniruledness.AbelianCover.FlasqueModuleCechVanishing
import Uniruledness.AbelianCover.InjectiveModuleSectionRestrictions
import Uniruledness.AbelianCover.ModuleHOneGlobalCokernel
import Uniruledness.AbelianCover.SchemeModuleCechConnectingRefinement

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

private theorem affineCech_middleExact {S : ShortComplex X.Modules} [Injective S.X₂]
    (U : Index → X.Opens) : ModuleCechOneExact U S.X₂ :=
  moduleCechOneExact_of_surjective_restrictions U S.X₂
    (fun h => injectiveSchemeModule_restrict_surjective X S.X₂ h)

set_option backward.isDefEq.respectTransparency false in
private theorem affineCech_sectionsLift {S : ShortComplex X.Modules} [S.X₁.IsQuasicoherent]
    (hS : S.ShortExact) (U : Index → X.Opens) (hAffine : ∀ i, IsAffineOpen (U i))
    (i : Index) : Function.Surjective (S.g.app (({i} : Finset Index).inf U)) := by
  let j := (hAffine i).fromSpec
  have hA : j ''ᵁ (⊤ : (Spec Γ(X, U i)).Opens) = U i := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact (hAffine i).opensRange_fromSpec
  rw [Finset.inf_singleton, ← hA]
  exact moduleShortExact_affine_sections_surjective_of_quasicoherentKernel hS j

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
  let Cech := schemeModuleCechCoverConnecting K f U hCover hS
    (affineCech_middleExact (S := S) U) (affineCech_sectionsLift hS U hAffine)
  exact Cech.symm.trans (moduleHOneGlobalCokernelEquiv K f hS)

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- On finite affine covers, the map to first derived global sections
is compatible with restricting a Čech class to a refinement. -/
theorem affineCoverCechDerivedHOneEquiv_refinement (M : X.Modules) [M.IsQuasicoherent]
    {J : Type} [DecidableEq J] [Fintype J]
    (U : Index → X.Opens) (V : J → X.Opens) (ρ : J → Index)
    (hρ : ∀ j, V j ≤ U (ρ j))
    (hAffineU : ∀ i, IsAffineOpen (U i)) (hAffineV : ∀ j, IsAffineOpen (V j))
    (hU : iSup U = ⊤) (hV : iSup V = ⊤)
    (c : ModulePresheafCechHOne (schemeModuleGroundPresheaf K f M) U) :
    letI := schemeModuleGroundLinear K f
    affineCoverCechDerivedHOneEquiv K f M V hAffineV hV
      (modulePresheafCechRefinementHOne (schemeModuleGroundPresheaf K f M) U V ρ hρ c) =
      affineCoverCechDerivedHOneEquiv K f M U hAffineU hU c := by
  letI := schemeModuleGroundLinear K f
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  let hMU := affineCech_middleExact (S := S) U
  let hMV := affineCech_middleExact (S := S) V
  let hLU := affineCech_sectionsLift hS U hAffineU
  let hLV := affineCech_sectionsLift hS V hAffineV
  let C := schemeModuleCechCoverConnecting K f U hU hS hMU hLU
  let E := schemeModuleCechCoverConnecting K f V hV hS hMV hLV
  let D := moduleHOneGlobalCokernelEquiv K f hS
  let R := modulePresheafCechRefinementHOne (schemeModuleGroundPresheaf K f M) U V ρ hρ
  change D (E.symm (R c)) = D (C.symm c)
  apply congrArg D
  apply E.injective
  rw [LinearEquiv.apply_symm_apply]
  have h := schemeModuleCechCoverConnecting_refinement K f U V ρ hρ hS hU hV hMU hMV hLU hLV (C.symm c)
  change R (C (C.symm c)) = E (C.symm c) at h
  simpa only [LinearEquiv.apply_symm_apply] using h

end

end Uniruledness.AbelianCover
