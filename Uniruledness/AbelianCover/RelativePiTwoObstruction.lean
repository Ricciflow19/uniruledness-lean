import Uniruledness.AbelianCover.HomotopyGroupInducedMap
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Adjusting relative second homotopy classes by a boundary class
with nonzero mod-two normal obstruction. -/

namespace Uniruledness.AbelianCover

open Function
open scoped Topology Topology.Homotopy

noncomputable section

/-- If every obstruction value occurs on the image of the boundary
group, every relative class has a zero-obstruction representative. -/
theorem surjective_ker_to_relativeQuotient {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (inclusion : A →+ B) (obstruction : B →+ C) (h : Surjective (obstruction.comp inclusion)) :
    Surjective ((QuotientAddGroup.mk' inclusion.range).comp obstruction.ker.subtype) := by
  intro x
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective inclusion.range x
  obtain ⟨u, hu⟩ := h (obstruction v)
  let w : obstruction.ker := ⟨v - inclusion u, by
    change obstruction (v - inclusion u) = 0
    rw [map_sub, show obstruction (inclusion u) = obstruction v from hu, sub_self]⟩
  refine ⟨w, ?_⟩
  change (QuotientAddGroup.mk' inclusion.range) (v - inclusion u) = (QuotientAddGroup.mk' inclusion.range) v
  rw [map_sub, show (QuotientAddGroup.mk' inclusion.range) (inclusion u) = 0 from
    (QuotientAddGroup.eq_zero_iff (inclusion u)).mpr ⟨u, rfl⟩, sub_zero]

/-- A class with odd obstruction makes the boundary obstruction map
surjective onto the two-element group. -/
theorem relativeQuotient_has_zero_modTwo_representatives {A B : Type*}
    [AddCommGroup A] [AddCommGroup B]
    (inclusion : A →+ B) (obstruction : B →+ ZMod 2)
    (odd : ∃ u, obstruction (inclusion u) = 1) :
    Surjective ((QuotientAddGroup.mk' inclusion.range).comp obstruction.ker.subtype) := by
  apply surjective_ker_to_relativeQuotient
  obtain ⟨u, hu⟩ := odd
  intro v
  fin_cases v
  · exact ⟨0, by simp <;> rfl⟩
  · exact ⟨u, hu⟩

private abbrev PiTwo (X : Type*) [TopologicalSpace X] (x : X) :=
  Additive (HomotopyGroup (Fin 2) X x)

/-- For the second homotopy group of an ambient space, an odd
obstruction on a boundary sphere lets one choose obstruction-zero
representatives modulo the image of the boundary. -/
theorem relativePiTwo_has_zero_modTwo_representatives {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f : C(X, Y)) (hf : f x = y) (obstruction : PiTwo Y y →+ ZMod 2) :
    let i : PiTwo X x →+ PiTwo Y y := (homotopyGroupInducedMap (N := Fin 2) f hf).toAdditive
    (∃ u, obstruction (i u) = 1) →
      Surjective ((QuotientAddGroup.mk' i.range).comp obstruction.ker.subtype) := by
  dsimp only
  exact relativeQuotient_has_zero_modTwo_representatives _ _

end

end Uniruledness.AbelianCover
