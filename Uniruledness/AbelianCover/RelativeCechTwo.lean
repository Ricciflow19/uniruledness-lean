import Uniruledness.AbelianCover.CechDominatedPotentials

/-!
# Primitives of relative degree-two Čech cocycles
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

/-- A degree-two cocycle on the full Čech simplex that vanishes on the
omitted triangles admits a primitive vanishing on the omitted edges,
provided edge cocycles on the omitted complex have vertex potentials. -/
theorem relativeCechTwo_exact_of_edgePotentials {M : Type*} [AddCommGroup M]
    (C : CechChartComplex)
    (hPot : ∀ c : MaximalChart → MaximalChart → M,
      (∀ x y z, {x, y, z} ∈ C → c x z = c x y + c y z) →
      ∃ f : MaximalChart → M, ∀ x y, {x, y} ∈ C → c x y = f y - f x)
    (b : MaximalChart → MaximalChart → MaximalChart → M)
    (hb : ∀ x y z w, b y z w - b x z w + b x y w - b x y z = 0)
    (hZero : ∀ x y z, {x, y, z} ∈ C → b x y z = 0) :
    ∃ c : MaximalChart → MaximalChart → M,
      (∀ x y, {x, y} ∈ C → c x y = 0) ∧
      (∀ x y z, b x y z = c y z - c x z + c x y) := by
  let a (x y : MaximalChart) := b 0 x y
  have hPrim (x y z : MaximalChart) : b x y z = a y z - a x z + a x y := by
    have h := hb 0 x y z
    change b x y z - a y z + a x z - a x y = 0 at h
    calc
      b x y z = (b x y z - a y z + a x z - a x y) + (a y z - a x z + a x y) := by abel
      _ = _ := by rw [h, zero_add]
  have hClosed (x y z : MaximalChart) (h : {x, y, z} ∈ C) : a x z = a x y + a y z := by
    have hz : a y z - a x z + a x y = 0 := (hPrim x y z).symm.trans (hZero x y z h)
    calc
      a x z = a x y + a y z - (a y z - a x z + a x y) := by abel
      _ = _ := by rw [hz, sub_zero]
  obtain ⟨f, hf⟩ := hPot a hClosed
  let c (x y : MaximalChart) := a x y - (f y - f x)
  refine ⟨c, ?_, ?_⟩
  · intro x y h
    change a x y - (f y - f x) = 0
    rw [hf x y h, sub_self]
  · intro x y z
    rw [hPrim]
    change a y z - a x z + a x y =
      (a y z - (f z - f y)) - (a x z - (f z - f x)) + (a x y - (f y - f x))
    abel

/-- Dominated-vertex reductions yield exactness in relative degree two. -/
theorem relativeCechTwo_exact_of_dominatedCollapses {M : Type*} [AddCommGroup M]
    {C : CechChartComplex} {a : MaximalChart}
    (hC : CechClosedUnderFaces C)
    (h : Relation.ReflTransGen DominatedCechCollapse C {{a}})
    (b : MaximalChart → MaximalChart → MaximalChart → M)
    (hb : ∀ x y z w, b y z w - b x z w + b x y w - b x y z = 0)
    (hZero : ∀ x y z, {x, y, z} ∈ C → b x y z = 0) :
    ∃ c : MaximalChart → MaximalChart → M,
      (∀ x y, {x, y} ∈ C → c x y = 0) ∧
      (∀ x y z, b x y z = c y z - c x z + c x y) :=
  relativeCechTwo_exact_of_edgePotentials C (cechEdgePotential_of_dominatedCollapses hC h) b hb hZero

end Uniruledness.AbelianCover
