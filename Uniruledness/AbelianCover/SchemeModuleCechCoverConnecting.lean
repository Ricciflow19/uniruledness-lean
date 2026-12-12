import Uniruledness.AbelianCover.SchemeModuleCechGlobalSections

/-!
# The Čech connecting map from a quotient of global sections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable {I : Type} [DecidableEq I] (U : I → X.Opens)
variable {S : ShortComplex X.Modules}

private abbrev P (M : X.Modules) := schemeModuleGroundPresheaf K f M
private abbrev globalMap := ((schemeModuleGroundPresheafMap K f S.g).app (op ⊤)).hom
private abbrev zeroMap (M : X.Modules) := modulePresheafCechDifferentialZero (P K f M) U
private abbrev oneMap (M : X.Modules) := modulePresheafCechDifferentialOne (P K f M) U

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The quotient of global sections is the quotient of zero-cocycles
for a cover, with their induced morphisms. -/
def schemeModuleCechGlobalCokernelEquiv (hU : iSup U = ⊤) :
    ((P K f S.X₃).obj (op ⊤) ⧸ (globalMap K f (S := S)).range) ≃ₗ[K]
      (↥(zeroMap K f U S.X₃).ker ⧸ (schemeModuleCechZeroCyclesMap K f U S.g).range) := by
  let E₂ := schemeModuleCechGlobalSectionsEquiv K f S.X₂ U hU
  let E₃ := schemeModuleCechGlobalSectionsEquiv K f S.X₃ U hU
  let g := globalMap K f (S := S)
  let J := schemeModuleCechZeroCyclesMap K f U S.g
  have hRange : g.range.map E₃.toLinearMap = J.range := by
    ext y
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨E₂ v, (schemeModuleCechGlobalSectionsEquiv_natural K f U S.g hU v).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨g (E₂.symm v), ⟨_, rfl⟩, ?_⟩
      change E₃ (g (E₂.symm v)) = J v
      rw [show E₃ (g (E₂.symm v)) = J (E₂ (E₂.symm v)) from
        schemeModuleCechGlobalSectionsEquiv_natural K f U S.g hU _, LinearEquiv.apply_symm_apply]
  exact Submodule.Quotient.equiv _ _ E₃ hRange

/-- In an acyclic extension, the global quotient computes the first
Čech cohomology of the kernel. -/
def schemeModuleCechCoverConnecting (hU : iSup U = ⊤) (hS : S.ShortExact)
    (hMiddle : ModuleCechOneExact U S.X₂)
    (hLift : ∀ i : I, Function.Surjective (S.g.app (({i} : Finset I).inf U))) :
    ((P K f S.X₃).obj (op ⊤) ⧸ (globalMap K f (S := S)).range) ≃ₗ[K]
      ModulePresheafCechHOne (P K f S.X₁) U :=
  (schemeModuleCechGlobalCokernelEquiv K f U (S := S) hU).trans
    (schemeModuleCechHOneEquivOfAcyclicMiddle K f U hS hMiddle hLift)

set_option backward.isDefEq.respectTransparency false in
/-- A global quotient class is represented by the differences of
local lifts of the global section. -/
theorem schemeModuleCechCoverConnecting_apply_lift {S : ShortComplex X.Modules}
    (hU : iSup U = ⊤) (hS : S.ShortExact) (hMiddle : ModuleCechOneExact U S.X₂)
    (hLift : ∀ i : I, Function.Surjective (S.g.app (({i} : Finset I).inf U)))
    (z : (P K f S.X₃).obj (op ⊤))
    (y : ModulePresheafCechZero (P K f S.X₂) U) (v : (oneMap K f U S.X₁).ker)
    (hy : (schemeModuleCechMap K f U S.g).τ₁ y =
      (schemeModuleCechGlobalSectionsEquiv K f S.X₃ U hU z).val)
    (hv : (schemeModuleCechMap K f U S.f).τ₂ v.val = zeroMap K f U S.X₂ y) :
    schemeModuleCechCoverConnecting K f U hU hS hMiddle hLift (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk v := by
  exact schemeModuleCechHOneEquivOfAcyclicMiddle_apply_lift K f U hS hMiddle hLift
    (schemeModuleCechGlobalSectionsEquiv K f S.X₃ U hU z) y v hy hv

end

end Uniruledness.AbelianCover
