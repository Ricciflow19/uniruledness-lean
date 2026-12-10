import Uniruledness.AbelianCover.SchemeLineDerivedChernIndependence

/-!
# First Chern classes under isomorphisms of line modules
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite

universe u

noncomputable section

variable {X : Scheme.{u}} {M N : X.Modules}

set_option backward.isDefEq.respectTransparency false in
private theorem moduleSectionRestriction_app (e : M ⟶ N) {U V : X.Opens} (h : V ≤ U) (s : Γ(M, U)) :
    moduleSectionRestriction N h (e.app U s) = e.app V (moduleSectionRestriction M h s) := by
  let j : op U ⟶ op V := (homOfLE h).op
  exact (ConcreteCategory.congr_hom (e.mapPresheaf.naturality j) s).symm

/-- A module isomorphism carries a local section frame to a frame. -/
def SchemeLineFrame.mapIso (e : M ≅ N) {U : X.Opens} (E : SchemeLineFrame M U) :
    SchemeLineFrame N U where
  sectionValue := e.hom.app U E.sectionValue
  isGenerator V h := by
    let z := moduleSectionRestriction M h E.sectionValue
    have hMap (a : Γ(X, V)) :
        a • moduleSectionRestriction N h (e.hom.app U E.sectionValue) = e.hom.app V (a • z) := by
      rw [moduleSectionRestriction_app, Scheme.Modules.Hom.app_smul]
    rw [funext hMap]
    exact (ConcreteCategory.bijective_of_isIso (e.hom.app V)).comp (E.isGenerator V h)

variable (K : Type u) [Field K] (f : X ⟶ Spec (CommRingCat.of K))
variable {I : Type} [DecidableEq I] (U : I → X.Opens)
variable (e : M ≅ N) (E : ∀ i, SchemeLineFrame M (U i))

set_option maxHeartbeats 7300000 in
set_option backward.isDefEq.respectTransparency false in
theorem schemeLineFrameTransitions_mapIso (i j : I) :
    (schemeLineFrameTransitions N U (fun k => (E k).mapIso e) K f).unit i j =
      (schemeLineFrameTransitions M U E K f).unit i j := by
  let T : Finset I := {i, j}
  let V := T.inf U
  have hi : V ≤ U i := Finset.inf_le (by simp [T])
  have hj : V ≤ U j := Finset.inf_le (by simp [T])
  let F := fun k => (E k).mapIso e
  let a := (schemeLineFrameTransitions M U E K f).unit i j
  let b := (schemeLineFrameTransitions N U F K f).unit i j
  let a₀ : Γ(X, V) := a.val
  let b₀ : Γ(X, V) := b.val
  have h := congrArg (e.hom.app V) (schemeLineFrameTransitions_unit_smul M U E K f i j)
  change e.hom.app V (a₀ • moduleSectionRestriction M hi (E i).sectionValue) =
    e.hom.app V (moduleSectionRestriction M hj (E j).sectionValue) at h
  rw [Scheme.Modules.Hom.app_smul, ← moduleSectionRestriction_app, ← moduleSectionRestriction_app] at h
  have hb := schemeLineFrameTransitions_unit_smul N U F K f i j
  change b₀ • moduleSectionRestriction N hi (F i).sectionValue =
    moduleSectionRestriction N hj (F j).sectionValue at hb
  apply Units.ext
  change b₀ = a₀
  exact ((F i).isGenerator V hi).injective (hb.trans h.symm)

set_option maxHeartbeats 5500000 in
set_option backward.isDefEq.respectTransparency false in
theorem schemeLineFrameChernClass_mapIso :
    schemeLineFrameChernClass N K f U (fun i => (E i).mapIso e) =
      schemeLineFrameChernClass M K f U E := by
  unfold schemeLineFrameChernClass cotangentCechUnitClass
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  funext i j
  change unitDLog K ((schemeLineFrameTransitions N U (fun k => (E k).mapIso e) K f).unit i j) =
    unitDLog K ((schemeLineFrameTransitions M U E K f).unit i j)
  exact congrArg (unitDLog K) (schemeLineFrameTransitions_mapIso K f U e E i j)

local instance lineChernIsomorphismHasExt (Y : Scheme.{u}) : HasExt.{u} Y.Modules :=
  hasExt_of_enoughInjectives Y.Modules

include e in
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Isomorphic line modules have the same first derived cotangent Chern class,
even when computed in unrelated affine frames. -/
theorem schemeLineDerivedChernClass_eq_of_iso [Fintype I] [IsSeparated f]
    {J : Type} [DecidableEq J] [Fintype J] (V : J → X.Opens)
    (hA : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf U))
    (hB : ∀ T : Finset J, T.Nonempty → IsAffineOpen (T.inf V))
    (hU : iSup U = ⊤) (hV : iSup V = ⊤) (F : ∀ i, SchemeLineFrame N (V i)) :
    schemeLineFrameDerivedChernClass K f M U hA hU E =
      schemeLineFrameDerivedChernClass K f N V hB hV F := by
  letI := schemeModuleGroundLinear K f
  let C := affineCoverCotangentCechDerivedHOneEquiv K f U hA hU
  let E' := fun i => (E i).mapIso e
  calc
    _ = schemeLineFrameDerivedChernClass K f N U hA hU E' :=
      congrArg C (schemeLineFrameChernClass_mapIso K f U e E).symm
    _ = _ := schemeLineFrameDerivedChernClass_eq_of_covers K f N U V hA hB hU hV E' F

end

end Uniruledness.AbelianCover
