import Uniruledness.AbelianCover.CotangentCechRefinementNaturality
import Uniruledness.AbelianCover.SchemeModuleCechCoverConnecting

/-!
# The first Čech connecting map is compatible with cover refinement
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable {I J : Type} [DecidableEq I] [DecidableEq J]
variable (U : I → X.Opens) (V : J → X.Opens) (ρ : J → I) (hρ : ∀ j, V j ≤ U (ρ j))
variable {S : ShortComplex X.Modules}

private abbrev P (M : X.Modules) := schemeModuleGroundPresheaf K f M

section Lift

variable (hU : iSup U = ⊤) (hS : S.ShortExact)
variable (hLift : ∀ i : I, Function.Surjective (S.g.app (({i} : Finset I).inf U)))

set_option maxHeartbeats 5500000 in
set_option backward.isDefEq.respectTransparency false in
include hS hLift in
private theorem schemeModuleCechCover_exists_lift (z : (P K f S.X₃).obj (op ⊤)) :
    ∃ (y : ModulePresheafCechZero (P K f S.X₂) U)
      (v : (modulePresheafCechDifferentialOne (P K f S.X₁) U).ker),
      (schemeModuleCechMap K f U S.g).τ₁ y =
        (schemeModuleCechGlobalSectionsEquiv K f S.X₃ U hU z).val ∧
      (schemeModuleCechMap K f U S.f).τ₂ v.val =
        modulePresheafCechDifferentialZero (P K f S.X₂) U y := by
  let G := schemeModuleCechMap K f U S.g
  let F := schemeModuleCechMap K f U S.f
  let z₀ := schemeModuleCechGlobalSectionsEquiv K f S.X₃ U hU z
  let d₀ (M : X.Modules) := modulePresheafCechDifferentialZero (P K f M) U
  let d₁ (M : X.Modules) := modulePresheafCechDifferentialOne (P K f M) U
  choose y hy using fun i => hLift i (z₀.val i)
  have hy₀ : G.τ₁ y = z₀.val := funext hy
  have hy₁ : G.τ₂ (d₀ S.X₂ y) = 0 := by
    have h := (ConcreteCategory.congr_hom G.comm₁₂ y).symm
    change G.τ₂ (d₀ S.X₂ y) = d₀ S.X₃ (G.τ₁ y) at h
    exact h.trans ((congrArg (d₀ S.X₃) hy₀).trans z₀.property)
  have hvLift (i j : I) :
      ∃ v : ModulePresheafCechSection (P K f S.X₁) U {i, j},
        S.f.app (({i, j} : Finset I).inf U) v = (d₀ S.X₂ y) i j :=
    (moduleShortExact_sections_kernel hS (({i, j} : Finset I).inf U)).2 _
      (congrArg (fun z : ModulePresheafCechOne (P K f S.X₃) U => z i j) hy₁)
  choose v hv using hvLift
  have hv₁ : F.τ₂ v = d₀ S.X₂ y := funext fun i => funext fun j => hv i j
  have hInject : Function.Injective F.τ₃ := by
    intro x x' h
    funext i j k
    exact (moduleShortExact_sections_kernel hS (({i, j, k} : Finset I).inf U)).1
      (congrArg (fun z : ModulePresheafCechTwo (P K f S.X₂) U => z i j k) h)
  have hv₂ : d₁ S.X₁ v = 0 := by
    apply hInject
    have h := (ConcreteCategory.congr_hom F.comm₂₃ v).symm
    change F.τ₃ (d₁ S.X₁ v) = d₁ S.X₂ (F.τ₂ v) at h
    exact h.trans ((congrArg (d₁ S.X₂) hv₁).trans
      ((modulePresheafCech_square (P K f S.X₂) U y).trans F.τ₃.hom.map_zero.symm))
  exact ⟨y, ⟨v, hv₂⟩, hy₀, hv₁⟩

end Lift

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Refining a cover restricts the local lifts of each global section.
The connecting class from the common global quotient is therefore
compatible with the refinement map on first Čech cohomology. -/
theorem schemeModuleCechCoverConnecting_refinement (hS : S.ShortExact)
    (hU : iSup U = ⊤) (hV : iSup V = ⊤)
    (hMiddleU : ModuleCechOneExact U S.X₂) (hMiddleV : ModuleCechOneExact V S.X₂)
    (hLiftU : ∀ i : I, Function.Surjective (S.g.app (({i} : Finset I).inf U)))
    (hLiftV : ∀ j : J, Function.Surjective (S.g.app (({j} : Finset J).inf V)))
    (q : (P K f S.X₃).obj (op ⊤) ⧸ ((schemeModuleGroundPresheafMap K f S.g).app (op ⊤)).hom.range) :
    modulePresheafCechRefinementHOne (P K f S.X₁) U V ρ hρ
      (schemeModuleCechCoverConnecting K f U hU hS hMiddleU hLiftU q) =
    schemeModuleCechCoverConnecting K f V hV hS hMiddleV hLiftV q := by
  obtain ⟨z, rfl⟩ := ((schemeModuleGroundPresheafMap K f S.g).app (op ⊤)).hom.range.mkQ_surjective q
  obtain ⟨y, v, hy, hv⟩ := schemeModuleCechCover_exists_lift K f U hU hS hLiftU z
  let R (M : X.Modules) := modulePresheafCechRefinement (P K f M) U V ρ hρ
  let y' := (R S.X₂).τ₁ y
  let v' := modulePresheafCechRefinementCyclesOne (P K f S.X₁) U V ρ hρ v
  have hy' : (schemeModuleCechMap K f V S.g).τ₁ y' =
      (schemeModuleCechGlobalSectionsEquiv K f S.X₃ V hV z).val := by
    have h := modulePresheafCechRefinement_natural_zero U V ρ hρ (schemeModuleGroundPresheafMap K f S.g) y
    exact h.symm.trans ((congrArg (fun x => (R S.X₃).τ₁ x) hy).trans
      (schemeModuleCechGlobalSectionsEquiv_refinement U V ρ hρ f S.X₃ hU hV z))
  have hv' : (schemeModuleCechMap K f V S.f).τ₂ v'.val =
      modulePresheafCechDifferentialZero (P K f S.X₂) V y' := by
    have h := modulePresheafCechRefinement_natural_one U V ρ hρ (schemeModuleGroundPresheafMap K f S.f) v.val
    exact h.symm.trans ((congrArg (fun x => (R S.X₂).τ₂ x) hv).trans
      (ConcreteCategory.congr_hom (R S.X₂).comm₁₂ y).symm)
  change modulePresheafCechRefinementHOne (P K f S.X₁) U V ρ hρ
      (schemeModuleCechCoverConnecting K f U hU hS hMiddleU hLiftU (Submodule.Quotient.mk z)) =
    schemeModuleCechCoverConnecting K f V hV hS hMiddleV hLiftV (Submodule.Quotient.mk z)
  rw [schemeModuleCechCoverConnecting_apply_lift K f U hU hS hMiddleU hLiftU z y v hy hv,
    schemeModuleCechCoverConnecting_apply_lift K f V hV hS hMiddleV hLiftV z y' v' hy' hv']
  exact modulePresheafCechRefinementHOne_apply_mk (P K f S.X₁) U V ρ hρ v

end

end Uniruledness.AbelianCover
