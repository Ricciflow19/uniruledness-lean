import Mathlib.Data.Fintype.Powerset
import Uniruledness.AbelianCover.NegativeHWeightMasks
import Uniruledness.AppendixA.CharacterMonoids

/-!
# Collapses in the missing simplices of the toric Čech complex
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

abbrev CechChartComplex := Finset (Finset MaximalChart)

/-- The charts containing a fixed ray. -/
def chartsContainingRay (a : Fin 6) : Finset MaximalChart :=
  Finset.univ.filter fun i => a ∈ chartFacets i

/-- A simplex is excluded for a weight if all its charts contain a common
bad ray. These simplices form a subcomplex of the full Čech simplex. -/
def excludedCechFaces (B : Finset (Fin 6)) : CechChartComplex :=
  B.biUnion fun a => (chartsContainingRay a).powerset.erase ∅

theorem mem_excludedCechFaces {B : Finset (Fin 6)} {J : Finset MaximalChart} :
    J ∈ excludedCechFaces B ↔ J.Nonempty ∧ ∃ a ∈ B, ∀ i ∈ J, a ∈ chartFacets i := by
  unfold excludedCechFaces chartsContainingRay
  simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.nonempty_iff_ne_empty]
  aesop

/-- A vertex can be removed when every face containing it can be enlarged
by its dominating vertex. -/
def IsDominatedCechVertex (C : CechChartComplex) (v w : MaximalChart) : Prop :=
  v ≠ w ∧ {v} ∈ C ∧ {w} ∈ C ∧ ∀ S ∈ C, v ∈ S → insert w S ∈ C

instance (C : CechChartComplex) (v w : MaximalChart) : Decidable (IsDominatedCechVertex C v w) := by
  unfold IsDominatedCechVertex
  infer_instance

def DominatedCechCollapse (C D : CechChartComplex) : Prop :=
  ∃ v w : MaximalChart, IsDominatedCechVertex C v w ∧ D = C.filter (fun S => v ∉ S)

private def findDominatedCechVertex (C : CechChartComplex) : Option (MaximalChart × MaximalChart) :=
  let V := (List.finRange 8).filter fun v => {v} ∈ C
  (V.flatMap fun v => V.map fun w => (v, w)).find? fun e => decide (IsDominatedCechVertex C e.1 e.2)

private def collapseCechComplex : ℕ → CechChartComplex → CechChartComplex
  | 0, C => C
  | n + 1, C =>
    match findDominatedCechVertex C with
    | none => C
    | some (v, _) => collapseCechComplex n (C.filter fun S => v ∉ S)

private theorem collapseCechComplex_sound (n : ℕ) (C : CechChartComplex) :
    Relation.ReflTransGen DominatedCechCollapse C (collapseCechComplex n C) := by
  induction n generalizing C with
  | zero => exact .refl
  | succ n ih =>
    rw [collapseCechComplex]
    cases h : findDominatedCechVertex C with
    | none => exact .refl
    | some p =>
      rcases p with ⟨v, w⟩
      have hvw : IsDominatedCechVertex C v w := by
        unfold findDominatedCechVertex at h
        have hTest : decide (IsDominatedCechVertex C (v, w).1 (v, w).2) = true :=
          List.find?_some (p := fun p : MaximalChart × MaximalChart =>
            decide (IsDominatedCechVertex C p.1 p.2)) h
        exact of_decide_eq_true hTest
      exact (Relation.ReflTransGen.single ⟨v, w, hvw, rfl⟩).trans (ih _)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
private theorem negativeHExcludedCech_checked :
    ∀ B ∈ negativeHWeightMasks, B ≠ Finset.univ →
      ∃ i : MaximalChart, collapseCechComplex 8 (excludedCechFaces B) = {{i}} := by
  decide

/-- For a proper ray mask of `-kH`, the missing Čech simplices reduce to
a vertex by successively removing dominated charts. -/
theorem negativeHExcludedCech_collapses (k : ℤ) (hk : 0 < k) (m : Ray)
    (h : negativeHBadRays k m ≠ Finset.univ) :
    ∃ i : MaximalChart, Relation.ReflTransGen DominatedCechCollapse
      (excludedCechFaces (negativeHBadRays k m)) {{i}} := by
  obtain ⟨i, hi⟩ := negativeHExcludedCech_checked _ (negativeHBadRays_mem_masks k hk m) h
  exact ⟨i, hi ▸ collapseCechComplex_sound 8 _⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
private theorem fullExcludedCech_withoutRayZeroFacet_checked :
    ∃ i : MaximalChart,
      collapseCechComplex 8 ((excludedCechFaces Finset.univ).erase (chartsContainingRay 0)) = {{i}} := by
  decide

/-- With all rays bad, deletion of the maximal triangle of charts
containing ray zero permits the same dominated-vertex reductions. -/
theorem fullExcludedCech_withoutRayZeroFacet_collapses :
    ∃ i : MaximalChart, Relation.ReflTransGen DominatedCechCollapse
      ((excludedCechFaces Finset.univ).erase (chartsContainingRay 0)) {{i}} := by
  obtain ⟨i, hi⟩ := fullExcludedCech_withoutRayZeroFacet_checked
  exact ⟨i, hi ▸ collapseCechComplex_sound 8 _⟩


/-- The additional masks for the trivial line bundle when the first
coordinate of the weight vanishes. -/
def zeroHRayMasksAtXZero : List (Finset (Fin 6)) :=
  [∅, {3}, {4}, {1, 3}, {1, 4}, {1, 3, 4}, {2}, {2, 3}, {2, 4}]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
private theorem zeroHRayMasksAtXZero_checked :
    ∀ B ∈ zeroHRayMasksAtXZero, B ≠ ∅ →
      ∃ i : MaximalChart, collapseCechComplex 8 (excludedCechFaces B) = {{i}} := by
  decide

/-- The nonempty extra masks for the trivial line bundle collapse under
the same dominated-vertex reductions. -/
theorem zeroHRayMaskAtXZero_collapse (B : Finset (Fin 6)) (hB : B ∈ zeroHRayMasksAtXZero)
    (hNonempty : B ≠ ∅) :
    ∃ i : MaximalChart, Relation.ReflTransGen DominatedCechCollapse (excludedCechFaces B) {{i}} := by
  obtain ⟨i, hi⟩ := zeroHRayMasksAtXZero_checked B hB hNonempty
  exact ⟨i, hi ▸ collapseCechComplex_sound 8 _⟩

end Uniruledness.AbelianCover
