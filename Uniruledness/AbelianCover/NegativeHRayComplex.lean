import Mathlib.Data.Fintype.Powerset
import Uniruledness.AbelianCover.NegativeHWeightMasks
import Uniruledness.AppendixA.CharacterMonoids

/-!
# Elementary collapses of the negative H weight complexes
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

abbrev RayFace := Finset (Fin 6)
abbrev RayFaceComplex := Finset RayFace

/-- The nonempty faces of the toric fan induced on a set of rays. -/
def inducedRayComplex (B : RayFace) : RayFaceComplex :=
  B.powerset.filter fun S => S.Nonempty ∧ ∃ i : MaximalChart, S ⊆ chartFacets i

/-- A codimension-one face with precisely one proper coface can be
removed together with that coface. -/
def IsFreeRayPair (C : RayFaceComplex) (S T : RayFace) : Prop :=
  S ∈ C ∧ T ∈ C ∧ S ⊂ T ∧ S.card + 1 = T.card ∧
    ∀ U ∈ C, S ⊂ U → U = T

instance (C : RayFaceComplex) (S T : RayFace) : Decidable (IsFreeRayPair C S T) := by
  unfold IsFreeRayPair
  infer_instance

def ElementaryRayCollapse (C D : RayFaceComplex) : Prop :=
  ∃ S T : RayFace, IsFreeRayPair C S T ∧ D = (C.erase S).erase T

private def rayFacesInOrder : List RayFace :=
  ((List.finRange 6).sublists.map List.toFinset).filter fun S => S ∈ inducedRayComplex Finset.univ

private def findFreeRayPair (C : RayFaceComplex) : Option (RayFace × RayFace) :=
  let L := rayFacesInOrder.filter fun S => S ∈ C
  (L.flatMap fun S => L.map fun T => (S, T)).find? fun p => decide (IsFreeRayPair C p.1 p.2)

private def performRayCollapses : ℕ → RayFaceComplex → RayFaceComplex
  | 0, C => C
  | n + 1, C =>
    match findFreeRayPair C with
    | none => C
    | some (S, T) => performRayCollapses n ((C.erase S).erase T)

private theorem performRayCollapses_sound (n : ℕ) (C : RayFaceComplex) :
    Relation.ReflTransGen ElementaryRayCollapse C (performRayCollapses n C) := by
  induction n generalizing C with
  | zero => exact .refl
  | succ n ih =>
    rw [performRayCollapses]
    cases h : findFreeRayPair C with
    | none => exact .refl
    | some p =>
      rcases p with ⟨S, T⟩
      have hFree : IsFreeRayPair C S T := by
        unfold findFreeRayPair at h
        have hTest : decide (IsFreeRayPair C (S, T).1 (S, T).2) = true :=
          List.find?_some (p := fun p : RayFace × RayFace => decide (IsFreeRayPair C p.1 p.2)) h
        exact of_decide_eq_true hTest
      exact (Relation.ReflTransGen.single ⟨S, T, hFree, rfl⟩).trans (ih _)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem negativeHWeightMasks_checked :
    ∀ B ∈ negativeHWeightMasks, B ≠ Finset.univ →
      ∃ i : Fin 6, performRayCollapses 14 (inducedRayComplex B) = {{i}} := by
  decide

/-- For every proper ray mask of `-kH`, the induced fan complex collapses
to a vertex. -/
theorem negativeHWeightComplex_collapses (k : ℤ) (hk : 0 < k) (m : Ray)
    (h : negativeHBadRays k m ≠ Finset.univ) :
    ∃ i : Fin 6, Relation.ReflTransGen ElementaryRayCollapse
      (inducedRayComplex (negativeHBadRays k m)) {{i}} := by
  obtain ⟨i, hi⟩ := negativeHWeightMasks_checked _ (negativeHBadRays_mem_masks k hk m) h
  refine ⟨i, ?_⟩
  rw [← hi]
  exact performRayCollapses_sound 14 _

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem fullRayComplex_withoutFirstFacet_checked :
    ∃ i : Fin 6, performRayCollapses 14 ((inducedRayComplex Finset.univ).erase (chartFacets 0)) =
      {{i}} := by
  decide

/-- The full fan complex becomes collapsible after deletion of one
maximal two-dimensional face. -/
theorem fullRayComplex_withoutFirstFacet_collapses :
    ∃ i : Fin 6, Relation.ReflTransGen ElementaryRayCollapse
      ((inducedRayComplex Finset.univ).erase (chartFacets 0)) {{i}} := by
  obtain ⟨i, hi⟩ := fullRayComplex_withoutFirstFacet_checked
  refine ⟨i, ?_⟩
  rw [← hi]
  exact performRayCollapses_sound 14 _

end Uniruledness.AbelianCover
