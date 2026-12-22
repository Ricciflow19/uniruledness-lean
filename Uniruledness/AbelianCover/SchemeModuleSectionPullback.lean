import Uniruledness.AppendixA.PullbackFrames
import Uniruledness.AbelianCover.ModuleCechLifting

/-!
# Pullback of local sections of a scheme module
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable {X Y : Scheme.{u}} (p : Y ⟶ X) (M : X.Modules)

/-- The adjunction unit pulls a section back to the preimage open. -/
def schemeModuleSectionPullback {U : X.Opens} (s : Γ(M, U)) :
    Γ((Scheme.Modules.pullback p).obj M, p ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app U s

set_option backward.isDefEq.respectTransparency false in
theorem schemeModuleSectionPullback_restrict {U V : X.Opens} (h : V ≤ U) (s : Γ(M, U)) :
    schemeModuleSectionPullback p M (moduleRes M h s) =
      moduleRes ((Scheme.Modules.pullback p).obj M) (p.preimage_mono h)
        (schemeModuleSectionPullback p M s) := by
  let η := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M
  exact ConcreteCategory.congr_hom (η.mapPresheaf.naturality (homOfLE h).op) s

set_option backward.isDefEq.respectTransparency false in
theorem schemeModuleSectionPullback_smul {U : X.Opens} (a : Γ(X, U)) (s : Γ(M, U)) :
    schemeModuleSectionPullback p M (a • s) = p.app U a • schemeModuleSectionPullback p M s :=
  Scheme.Modules.Hom.app_smul ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M) a s

set_option backward.isDefEq.respectTransparency false in
theorem schemeModuleSectionPullback_natural {N : X.Modules} (φ : M ⟶ N) {U : X.Opens} (s : Γ(M, U)) :
    schemeModuleSectionPullback p N (φ.app U s) =
      ((Scheme.Modules.pullback p).map φ).app (p ⁻¹ᵁ U) (schemeModuleSectionPullback p M s) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction p
  exact congrArg (fun ψ => ψ.app U s) (adj.unit.naturality φ)

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback of sections commutes with the composition isomorphism
of the pullback functors. -/
theorem schemeModuleSectionPullback_comp {Z : Scheme.{u}} (q : Z ⟶ Y)
    {U : X.Opens} (s : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp q p).inv.app M).app ((q ≫ p) ⁻¹ᵁ U)
      (schemeModuleSectionPullback (q ≫ p) M s) =
      schemeModuleSectionPullback q ((Scheme.Modules.pullback p).obj M) (schemeModuleSectionPullback p M s) := by
  let ap := Scheme.Modules.pullbackPushforwardAdjunction p
  let aq := Scheme.Modules.pullbackPushforwardAdjunction q
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (q ≫ p)
  let L := Scheme.Modules.pullback p ⋙ Scheme.Modules.pullback q
  let P := Scheme.Modules.pushforward (q ≫ p)
  let α := (Scheme.Modules.pullbackComp q p).inv
  let β := (Scheme.Modules.pushforwardComp q p).hom
  have hm : conjugateEquiv (ap.comp aq) adj α = β := Scheme.Modules.conjugateEquiv_pullbackComp_inv q p
  have h : (ap.comp aq).unit.app M ≫ β.app (L.obj M) = adj.unit.app M ≫ P.map (α.app M) := by
    rw [← hm]
    exact unit_conjugateEquiv (ap.comp aq) adj α M
  have e := congrArg (fun φ => φ.app U s) h
  simp only [β, P, Adjunction.comp_unit_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforwardComp_hom_app_app,
    ConcreteCategory.id_apply] at e
  exact e.symm

set_option backward.isDefEq.respectTransparency false in
/-- For an open immersion, pullback of sections is restriction,
under the canonical comparison of the two functors. -/
theorem schemeModuleSectionPullback_openImmersion [IsOpenImmersion p]
    {U : X.Opens} (s : Γ(M, U)) :
    ((Scheme.Modules.restrictFunctorIsoPullback p).hom.app M).app (p ⁻¹ᵁ U)
      (moduleRes M (p.image_preimage_le U) s) =
      schemeModuleSectionPullback p M s := by
  let r := Scheme.Modules.restrictAdjunction p
  let adj := Scheme.Modules.pullbackPushforwardAdjunction p
  have h := Adjunction.unit_leftAdjointUniq_hom_app r adj M
  exact congrArg (fun φ => φ.app U s) h

set_option backward.isDefEq.respectTransparency false in
/-- On the structure module, the adjunction unit is pullback of functions. -/
theorem schemeModuleSectionPullback_structureModule {U : X.Opens} (a : Γ(X, U)) :
    (pullbackStructureModuleIso p).hom.app (p ⁻¹ᵁ U)
      (schemeModuleSectionPullback p (structureModule X) a) = p.app U a := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction p
  let O := structureModule X
  let ψ := (Scheme.Modules.pushforward p).map (pullbackStructureModuleIso p).hom
  have h : adj.unit.app O ≫ ψ = pushforwardUnitMap p := by
    rw [show adj.unit.app O ≫ ψ = adj.homEquiv O (structureModule Y) (pullbackStructureModuleIso p).hom from
      (adj.homEquiv_unit O (structureModule Y) (pullbackStructureModuleIso p).hom).symm,
      pullbackStructureModuleIso_hom, Equiv.apply_symm_apply]
  have he := congrArg (fun m => m.app U a) h
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at he
  exact he.trans (pushforwardUnitMap_app p U a)

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling a section generator back through a trivialization gives
the generator of the pullback trivialization. -/
theorem schemeModuleSectionPullback_trivialization (E : M ≅ structureModule X) (U : X.Opens) :
    schemeModuleSectionPullback p M (E.inv.app U (1 : Γ(X, U))) =
      (pullbackFrame p E).inv.app (p ⁻¹ᵁ U) (1 : Γ(Y, p ⁻¹ᵁ U)) := by
  let V := p ⁻¹ᵁ U
  let e := pullbackStructureModuleIso p
  have he := schemeModuleSectionPullback_natural p (structureModule X) E.inv (1 : Γ(X, U))
  have hOne : schemeModuleSectionPullback p (structureModule X) (1 : Γ(X, U)) =
      e.inv.app V (1 : Γ(Y, V)) := by
    have h := schemeModuleSectionPullback_structureModule p (1 : Γ(X, U))
    rw [map_one] at h
    apply (ConcreteCategory.bijective_of_isIso (e.hom.app V)).injective
    exact h.trans (congrArg (fun α : structureModule Y ⟶ structureModule Y => α.app V (1 : Γ(Y, V)))
      e.inv_hom_id).symm
  rw [hOne] at he
  exact he

end

end Uniruledness.AbelianCover
