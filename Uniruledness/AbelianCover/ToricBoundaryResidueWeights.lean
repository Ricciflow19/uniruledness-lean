import Uniruledness.AbelianCover.NegativeHWeightMasks

/-!
# Laurent weights for the toric boundary residues of negative H
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

/-- Rays occurring in at least one maximal cone that contains the chosen ray. -/
def boundaryRayStar (a : Fin 6) : Finset (Fin 6) :=
  (Finset.univ.filter fun i : MaximalChart => a ∈ chartFacets i).biUnion chartFacets

theorem boundaryRayStar_eq (a : Fin 6) :
    boundaryRayStar a =
      (![({0, 2, 3, 4} : Finset (Fin 6)), {1, 3, 4, 5}, {0, 2, 3, 4, 5},
        Finset.univ, Finset.univ, {1, 2, 3, 4, 5}] : Fin 6 → Finset (Fin 6)) a := by
  fin_cases a <;> decide

/-- On the ray divisor, a residue weight has order zero on the divisor
and nonnegative orders on each adjoining ray. -/
def boundaryResidueWeight (k : ℤ) (a : Fin 6) (m : Ray) : Prop :=
  (ray a).dot m - (if a = 5 then k else 0) = 0 ∧
    ∀ b ∈ boundaryRayStar a, 0 ≤ (ray b).dot m - (if b = 5 then k else 0)

set_option maxHeartbeats 1800000 in
/-- For positive degree only the exceptional boundary admits a residue
weight, which is the constant weight. At degree zero all six divisors do. -/
theorem boundaryResidueWeight_iff (k : ℤ) (hk : 0 ≤ k) (a : Fin 6) (m : Ray) :
    boundaryResidueWeight k a m ↔ m = ⟨0, 0, 0⟩ ∧ (a = 0 ∨ k = 0) := by
  rcases m with ⟨x, y, z⟩
  have hUniv : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [boundaryResidueWeight, boundaryRayStar_eq, hUniv]
  fin_cases a <;>
    norm_num [Finset.forall_mem_insert, Finset.forall_mem_singleton, ray, Ray.dot,
      v0, v1, v2, v3, v4, v5] <;> omega

end Uniruledness.AbelianCover
