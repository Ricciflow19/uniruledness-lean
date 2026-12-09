import Mathlib.Tactic.Abel
import Uniruledness.AbelianCover.NegativeHBadCechComplex

/-!
# Primitives of relative degree-one Čech cocycles
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

/-- A function constant on every edge of a complex reduced to a single
vertex by dominated deletions is constant on all its vertices. -/
theorem cechVertexConstant_of_dominatedCollapses {M : Type*}
    {C : CechChartComplex} {a : MaximalChart}
    (h : Relation.ReflTransGen DominatedCechCollapse C {{a}})
    (f : MaximalChart → M) (hf : ∀ x y, {x, y} ∈ C → f x = f y) :
    ∀ x : MaximalChart, {x} ∈ C → f x = f a := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro x hx
    have heq : ({x} : Finset MaximalChart) = {a} := Finset.mem_singleton.mp hx
    have hxa : x = a := Finset.mem_singleton.mp (heq ▸ Finset.mem_singleton_self x)
    rw [hxa]
  | @head C D hStep _ ih =>
    obtain ⟨v, w, ⟨hn, hv, hw, hDom⟩, rfl⟩ := hStep
    have hOnRest : ∀ x y, {x, y} ∈ Finset.filter (fun S => v ∉ S) C → f x = f y :=
      fun x y hxy => hf x y (Finset.mem_filter.mp hxy).1
    intro x hx
    by_cases heq : x = v
    · subst x
      have hEdge : {v, w} ∈ C := by
        simpa only [Finset.pair_comm] using hDom {v} hv (Finset.mem_singleton_self v)
      have hw' : {w} ∈ Finset.filter (fun S => v ∉ S) C :=
        Finset.mem_filter.mpr ⟨hw, by simp [hn]⟩
      exact (hf v w hEdge).trans (ih hOnRest w hw')
    · have hx' : {x} ∈ Finset.filter (fun S => v ∉ S) C :=
        Finset.mem_filter.mpr ⟨hx, by simp [Ne.symm heq]⟩
      exact ih hOnRest x hx'

/-- A relative degree-one cocycle has a primitive vanishing on the
omitted vertices if the omitted complex reduces to a vertex. -/
theorem relativeCechOne_exact_of_dominatedCollapses {M : Type*} [AddCommGroup M]
    {C : CechChartComplex} {a : MaximalChart}
    (h : Relation.ReflTransGen DominatedCechCollapse C {{a}})
    (b : MaximalChart → MaximalChart → M)
    (hb : ∀ x y z, b x z = b x y + b y z)
    (hZero : ∀ x y, {x, y} ∈ C → b x y = 0) :
    ∃ f : MaximalChart → M, (∀ x, {x} ∈ C → f x = 0) ∧
      (∀ x y, b x y = f y - f x) := by
  let f (x : MaximalChart) := b a x
  have hPrimitive (x y : MaximalChart) : b x y = f y - f x := by
    have h := hb a x y
    change f y = f x + b x y at h
    rw [h]
    abel
  have hConst (x y : MaximalChart) (hxy : {x, y} ∈ C) : f x = f y := by
    have heq := (hPrimitive x y).symm.trans (hZero x y hxy)
    exact (sub_eq_zero.mp heq).symm
  have hDiag : f a = 0 := by
    have h := hPrimitive a a
    change f a = f a - f a at h
    simpa using h
  exact ⟨f, fun x hx => (cechVertexConstant_of_dominatedCollapses h f hConst x hx).trans hDiag,
    hPrimitive⟩

end Uniruledness.AbelianCover
