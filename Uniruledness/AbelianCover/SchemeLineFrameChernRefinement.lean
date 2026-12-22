import Uniruledness.AbelianCover.CotangentCechLineFrames
import Uniruledness.AbelianCover.CotangentCechUnitRefinement

/-!
# Restriction of actual line frames and their Čech Chern class
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable (K : Type u) [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable {I J : Type} [DecidableEq I] [DecidableEq J]
variable (U : I → X.Opens) (V : J → X.Opens) (ρ : J → I) (hρ : ∀ j, V j ≤ U (ρ j))
variable (M : X.Modules) (E : ∀ i, SchemeLineFrame M (U i))

private abbrev A := schemeSectionsOver K f
private abbrev refinedFrame (j : J) := (E (ρ j)).restrict M (hρ j)

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem schemeLineFrameTransitions_refinement_unit (j k : J) :
    (schemeLineFrameTransitions M V (refinedFrame U V ρ hρ M E) K f).unit j k =
      (cechUnitTransitionsRefinement (A K f) U V ρ hρ (schemeLineFrameTransitions M U E K f)).unit j k := by
  let S : Finset I := {ρ j, ρ k}
  let T : Finset J := {j, k}
  have h₁ : T.inf V ≤ V j := Finset.inf_le (by simp [T])
  have h₂ : T.inf V ≤ V k := Finset.inf_le (by simp [T])
  have h₁' : S.inf U ≤ U (ρ j) := Finset.inf_le (by simp [S])
  have h₂' : S.inf U ≤ U (ρ k) := Finset.inf_le (by simp [S])
  have h : T.inf V ≤ S.inf U := by
    rw [show S.inf U = U (ρ j) ⊓ U (ρ k) by simp [S]]
    exact le_inf (h₁.trans (hρ j)) (h₂.trans (hρ k))
  let a : Γ(X, S.inf U) := ((schemeLineFrameTransitions M U E K f).unit (ρ j) (ρ k)).val
  let b : Γ(X, T.inf V) := ((schemeLineFrameTransitions M V (refinedFrame U V ρ hρ M E) K f).unit j k).val
  let x := moduleSectionRestriction M (h₁.trans (hρ j)) (E (ρ j)).sectionValue
  let y := moduleSectionRestriction M (h₂.trans (hρ k)) (E (ρ k)).sectionValue
  have hOld : a • moduleSectionRestriction M h₁' (E (ρ j)).sectionValue =
      moduleSectionRestriction M h₂' (E (ρ k)).sectionValue :=
    schemeLineFrameTransitions_unit_smul M U E K f (ρ j) (ρ k)
  have hMap := congrArg (moduleSectionRestriction M h) hOld
  change M.val.map (homOfLE h).op (a • moduleSectionRestriction M h₁' (E (ρ j)).sectionValue) = _ at hMap
  rw [M.val.map_smul] at hMap
  change X.presheaf.map (homOfLE h).op a •
      moduleSectionRestriction M h (moduleSectionRestriction M h₁' (E (ρ j)).sectionValue) =
    moduleSectionRestriction M h (moduleSectionRestriction M h₂' (E (ρ k)).sectionValue) at hMap
  rw [moduleSectionRestriction_comp, moduleSectionRestriction_comp] at hMap
  have hNew := schemeLineFrameTransitions_unit_smul M V (refinedFrame U V ρ hρ M E) K f j k
  change b • moduleSectionRestriction M h₁ (moduleSectionRestriction M (hρ j) (E (ρ j)).sectionValue) =
    moduleSectionRestriction M h₂ (moduleSectionRestriction M (hρ k) (E (ρ k)).sectionValue) at hNew
  rw [moduleSectionRestriction_comp, moduleSectionRestriction_comp] at hNew
  rw [cechUnitTransitionsRefinement_unit _ _ _ _ _ _ _ _ h]
  apply Units.ext
  change b = X.presheaf.map (homOfLE h).op a
  apply ((E (ρ j)).isGenerator (T.inf V) (h₁.trans (hρ j))).injective
  change b • x = X.presheaf.map (homOfLE h).op a • x
  exact hNew.trans hMap.symm

set_option maxHeartbeats 5800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Refining the cover restricts the first Chern class to the class
of the restricted geometric frame family. -/
theorem schemeLineFrameChernClass_refinement :
    modulePresheafCechRefinementHOne (schemeCotangentPresheaf K f) U V ρ hρ
      (schemeLineFrameChernClass M K f U E) =
      schemeLineFrameChernClass M K f V (refinedFrame U V ρ hρ M E) := by
  let c := schemeLineFrameTransitions M U E K f
  let d := schemeLineFrameTransitions M V (refinedFrame U V ρ hρ M E) K f
  calc
    _ = cotangentCechUnitClass (A K f) V (cechUnitTransitionsRefinement (A K f) U V ρ hρ c) :=
      cotangentCechUnitClass_refinement (A K f) U V ρ hρ c
    _ = cotangentCechUnitClass (A K f) V d := by
      unfold cotangentCechUnitClass
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      funext j k
      exact congrArg (unitDLog K) (schemeLineFrameTransitions_refinement_unit K f U V ρ hρ M E j k).symm

end

end Uniruledness.AbelianCover
