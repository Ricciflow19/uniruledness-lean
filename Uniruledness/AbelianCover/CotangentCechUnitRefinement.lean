import Uniruledness.AbelianCover.CotangentCechCoverRefinement
import Uniruledness.AbelianCover.CotangentCechUnitTransitions

/-!
# Refinement of logarithmic transition classes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable {K : Type u} [Field K] {X : Scheme.{u}} (A : X.Opensᵒᵖ ⥤ CommAlgCat.{u} K)
variable {I J : Type} [DecidableEq I] [DecidableEq J]
variable (U : I → X.Opens) (V : J → X.Opens) (ρ : J → I) (hρ : ∀ j, V j ≤ U (ρ j))

include hρ in
private theorem refinementOpen_le {S : Finset I} {T : Finset J} (e : S ⊆ T.image ρ) :
    T.inf V ≤ S.inf U := by
  apply Finset.le_inf
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (e hi)
  exact (Finset.inf_le hj).trans (hρ j)

private def refinementUnitRes {S : Finset I} {T : Finset J} (e : S ⊆ T.image ρ) :
    CechSectionUnit A U S →* CechSectionUnit A V T :=
  Units.map (A.map (homOfLE (refinementOpen_le U V ρ hρ e)).op).hom.toMonoidHom

set_option backward.isDefEq.respectTransparency false in
private theorem refinementUnitRes_restrict {S T : Finset I} {S' T' : Finset J}
    (d : S ⊆ T) (d' : S' ⊆ T') (e : S ⊆ S'.image ρ) (e' : T ⊆ T'.image ρ)
    (x : CechSectionUnit A U S) :
    cechSectionUnitRes A V d' (refinementUnitRes A U V ρ hρ e x) =
      refinementUnitRes A U V ρ hρ e' (cechSectionUnitRes A U d x) := by
  apply Units.ext
  change A.map (homOfLE (Finset.le_inf fun _ hi => Finset.inf_le (d' hi))).op
      (A.map (homOfLE (refinementOpen_le U V ρ hρ e)).op x.val) =
    A.map (homOfLE (refinementOpen_le U V ρ hρ e')).op
      (A.map (homOfLE (Finset.le_inf fun _ hi => Finset.inf_le (d hi))).op x.val)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
  rfl

set_option maxHeartbeats 3800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restrict each transition unit to the corresponding overlap in a
refinement. The triple-intersection equation is preserved. -/
def cechUnitTransitionsRefinement (c : CechUnitTransitions A U) : CechUnitTransitions A V where
  unit j k := refinementUnitRes A U V ρ hρ (S := {ρ j, ρ k}) (T := {j, k}) (by simp) (c.unit (ρ j) (ρ k))
  cocycle j k l := by
    let S : Finset I := {ρ j, ρ k, ρ l}
    let T : Finset J := {j, k, l}
    let r := refinementUnitRes A U V ρ hρ (S := S) (T := T) (by simp [S, T])
    let p := cechSectionUnitRes A U (T := S) (by simp [S]) (c.unit (ρ j) (ρ k))
    let q := cechSectionUnitRes A U (T := S) (by simp [S]) (c.unit (ρ k) (ρ l))
    let s := cechSectionUnitRes A U (T := S) (by simp [S]) (c.unit (ρ j) (ρ l))
    have hp := refinementUnitRes_restrict A U V ρ hρ (T := S) (T' := T)
      (by simp [S]) (by simp [T]) (S' := {j, k}) (by simp) (by simp [S, T]) (c.unit (ρ j) (ρ k))
    have hq := refinementUnitRes_restrict A U V ρ hρ (T := S) (T' := T)
      (by simp [S]) (by simp [T]) (S' := {k, l}) (by simp) (by simp [S, T]) (c.unit (ρ k) (ρ l))
    have hs := refinementUnitRes_restrict A U V ρ hρ (T := S) (T' := T)
      (by simp [S]) (by simp [T]) (S' := {j, l}) (by simp) (by simp [S, T]) (c.unit (ρ j) (ρ l))
    exact (congrArg₂ (· * ·) hp hq).trans
      ((r.map_mul p q).symm.trans ((congrArg r (c.cocycle (ρ j) (ρ k) (ρ l))).trans hs.symm))

/-- The value on a refined pair is the restriction of its original
transition unit. -/
theorem cechUnitTransitionsRefinement_unit (c : CechUnitTransitions A U) (j k : J)
    (h : ({j, k} : Finset J).inf V ≤ ({ρ j, ρ k} : Finset I).inf U) :
    (cechUnitTransitionsRefinement A U V ρ hρ c).unit j k =
      Units.map (A.map (homOfLE h).op).hom.toMonoidHom (c.unit (ρ j) (ρ k)) :=
  rfl

set_option maxHeartbeats 3800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The logarithmic transition class restricts to the class represented
by the restricted transition units. -/
theorem cotangentCechUnitClass_refinement (c : CechUnitTransitions A U) :
    modulePresheafCechRefinementHOne (A ⋙ cotangentModuleFunctor K) U V ρ hρ
      (cotangentCechUnitClass A U c) =
    cotangentCechUnitClass A V (cechUnitTransitionsRefinement A U V ρ hρ c) := by
  unfold cotangentCechUnitClass
  rw [modulePresheafCechRefinementHOne_apply_mk]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  funext j k
  exact cotangentOfAlgHom_unitDLog K _ (c.unit (ρ j) (ρ k))

end

end Uniruledness.AbelianCover
