import Uniruledness.AppendixA.DivisorLattice
import Mathlib.Data.Finset.Powerset

/-!
# The ray conditions for the toric Čech weights of O(-kH)
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

/-- The rays at which the character does not define a section of
the invariant negative divisor `-k D₅`. -/
def negativeHBadRays (k : ℤ) (m : Ray) : Finset (Fin 6) :=
  Finset.univ.filter fun i => (ray i).dot m - (if i = 5 then k else 0) < 0

/-- The possible masks obtained from the six linear inequalities for
a weight of a negative multiple of H. -/
def negativeHWeightMasks : List (Finset (Fin 6)) :=
  [{5},
   {0, 2}, {1, 5}, {2, 5}, {3, 5}, {4, 5},
   {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5},
   {1, 3, 5}, {1, 4, 5}, {2, 3, 5}, {2, 4, 5},
   {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 1, 3, 5}, {0, 1, 4, 5},
   {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 4, 5}, {1, 3, 4, 5},
   {0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 1, 2, 4, 5},
   {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5}, Finset.univ]

set_option maxHeartbeats 3000000 in
/-- Every lattice weight for `-kH`, with `k > 0`, has one of the listed
ray masks. This exhausts both boundary and interior sign cases. -/
theorem negativeHBadRays_mem_masks (k : ℤ) (hk : 0 < k) (m : Ray) :
    negativeHBadRays k m ∈ negativeHWeightMasks := by
  rcases m with ⟨x, y, z⟩
  unfold negativeHBadRays
  rw [show (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} by decide]
  by_cases h₀ : x < 0 <;> by_cases h₁ : x + -y < 0 <;> by_cases h₂ : y < 0 <;>
    by_cases h₃ : z < 0 <;> by_cases h₄ : 2 * x + -y + -z < 0 <;>
    by_cases h₅ : -x - k < 0
  all_goals
    first
    | omega
    | simp only [Finset.filter_insert, Finset.filter_singleton, ray, Ray.dot, v0, v1, v2, v3, v4, v5,
        Fin.val_zero, Fin.val_one, Fin.val_natCast, Nat.reduceMod, Fin.reduceFinEq,
        ↓reduceIte, Int.zero_mul, Int.one_mul, add_zero, zero_add, sub_zero, neg_mul, one_mul,
        h₀, h₁, h₂, h₃, h₄, h₅]
      decide

end Uniruledness.AbelianCover
