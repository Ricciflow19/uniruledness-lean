import Mathlib.Tactic.Abel
import Uniruledness.AbelianCover.NegativeHBadCechComplex

/-!
# Edge cocycles on Čech complexes with dominated-vertex reductions
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

def CechClosedUnderFaces (C : CechChartComplex) : Prop :=
  ∀ ⦃S T : Finset MaximalChart⦄, T ∈ C → S.Nonempty → S ⊆ T → S ∈ C

theorem excludedCechFaces_closedUnderFaces (B : Finset (Fin 6)) :
    CechClosedUnderFaces (excludedCechFaces B) := by
  intro S T hT hS hST
  obtain ⟨_, a, ha, h⟩ := mem_excludedCechFaces.mp hT
  exact mem_excludedCechFaces.mpr ⟨hS, a, ha, fun i hi => h i (hST hi)⟩

private theorem cocycle_diag {M : Type*} [AddCommGroup M] {C : CechChartComplex}
    {c : MaximalChart → MaximalChart → M}
    (hc : ∀ x y z, {x, y, z} ∈ C → c x z = c x y + c y z)
    {v : MaximalChart} (hv : {v} ∈ C) : c v v = 0 := by
  have h := hc v v v (by simpa using hv)
  calc
    c v v = (c v v + c v v) - c v v := by abel
    _ = 0 := by rw [← h, sub_self]

private theorem edgePotential_of_dominatedRemoval {M : Type*} [AddCommGroup M]
    {C D : CechChartComplex} (hC : CechClosedUnderFaces C) (h : DominatedCechCollapse C D)
    (c : MaximalChart → MaximalChart → M)
    (hc : ∀ x y z, {x, y, z} ∈ C → c x z = c x y + c y z)
    (f : MaximalChart → M) (hf : ∀ x y, {x, y} ∈ D → c x y = f y - f x) :
    ∃ g : MaximalChart → M, ∀ x y, {x, y} ∈ C → c x y = g y - g x := by
  obtain ⟨v, w, ⟨hn, hv, hw, hDom⟩, rfl⟩ := h
  let g (x : MaximalChart) : M := if x = v then f w - c v w else f x
  have hEdge (y : MaximalChart) (hy : y ≠ v) (hvy : {v, y} ∈ C) :
      c v y = g y - g v := by
    have hT : {v, w, y} ∈ C := by
      simpa only [Finset.insert_comm] using hDom {v, y} hvy (by simp)
    have hW : {w, y} ∈ C := hC hT (by simp) (Finset.subset_insert _ _)
    have hD : {w, y} ∈ C.filter (fun S => v ∉ S) :=
      Finset.mem_filter.mpr ⟨hW, by simp [hn, Ne.symm hy]⟩
    rw [hc v w y hT, hf w y hD]
    simp only [g, hy, ↓reduceIte]
    abel
  refine ⟨g, fun x y hxy => ?_⟩
  by_cases hx : x = v
  · subst x
    by_cases hy : y = v
    · subst y
      rw [cocycle_diag hc hv, sub_self]
    · exact hEdge y hy hxy
  · by_cases hy : y = v
    · subst y
      have hvx : {v, x} ∈ C := by simpa only [Finset.pair_comm] using hxy
      have hSet : ({v, x, v} : Finset MaximalChart) = {v, x} := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hT : {v, x, v} ∈ C := hSet.symm ▸ hvx
      have hReverse := hc v x v hT
      calc
        c x v = (c v x + c x v) - c v x := by abel
        _ = g v - g x := by rw [← hReverse, cocycle_diag hc hv, hEdge x hx hvx]; abel
    · have hD : {x, y} ∈ C.filter (fun S => v ∉ S) :=
        Finset.mem_filter.mpr ⟨hxy, by simp [Ne.symm hx, Ne.symm hy]⟩
      simpa only [g, hx, hy, ↓reduceIte] using hf x y hD

set_option maxHeartbeats 1800000 in
/-- An additive edge cocycle has a vertex potential if the complex
reduces to a vertex by deleting dominated vertices. -/
theorem cechEdgePotential_of_dominatedCollapses {M : Type*} [AddCommGroup M]
    {C : CechChartComplex} {a : MaximalChart}
    (hC : CechClosedUnderFaces C)
    (h : Relation.ReflTransGen DominatedCechCollapse C {{a}})
    (c : MaximalChart → MaximalChart → M)
    (hc : ∀ x y z, {x, y, z} ∈ C → c x z = c x y + c y z) :
    ∃ f : MaximalChart → M, ∀ x y, {x, y} ∈ C → c x y = f y - f x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨fun _ => 0, fun x y hxy => ?_⟩
    have hPair : {x, y} = ({a} : Finset MaximalChart) := Finset.mem_singleton.mp hxy
    have hx : x = a := Finset.mem_singleton.mp (hPair ▸ Finset.mem_insert_self x {y})
    have hy : y = a := Finset.mem_singleton.mp (hPair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    subst x
    subst y
    simpa using cocycle_diag hc (Finset.mem_singleton_self {a})
  | @head C D hStep _ ih =>
    have hSubset : ∀ S ∈ D, S ∈ C := by
      rcases hStep with ⟨v, w, hvw, rfl⟩
      exact fun S hS => (Finset.mem_filter.mp hS).1
    have hClosed : CechClosedUnderFaces D := by
      rcases hStep with ⟨v, w, hvw, rfl⟩
      intro S T hT hS hST
      obtain ⟨hTC, hn⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨hC hTC hS hST, fun hv => hn (hST hv)⟩
    obtain ⟨f, hf⟩ := ih hClosed (fun x y z hT => hc x y z (hSubset _ hT))
    exact edgePotential_of_dominatedRemoval hC hStep c hc f hf

end Uniruledness.AbelianCover
