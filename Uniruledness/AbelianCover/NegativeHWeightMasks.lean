import Uniruledness.AppendixA.DivisorLattice
import Uniruledness.AppendixA.CharacterMonoids
import Mathlib.Tactic.NormNum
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
  let P (i : Fin 6) : Prop := (ray i).dot ⟨x, y, z⟩ - (if i = 5 then k else 0) < 0
  let _ : DecidablePred P := fun i => inferInstanceAs
    (Decidable ((ray i).dot ⟨x, y, z⟩ - (if i = 5 then k else 0) < 0))
  change Finset.univ.filter P ∈ negativeHWeightMasks
  have p₀ : P 0 ↔ x < 0 := by norm_num [P, ray, Ray.dot, v0]
  have p₁ : P 1 ↔ x + -y < 0 := by norm_num [P, ray, Ray.dot, v1]
  have p₂ : P 2 ↔ y < 0 := by norm_num [P, ray, Ray.dot, v2]
  have p₃ : P 3 ↔ z < 0 := by norm_num [P, ray, Ray.dot, v3]
  have p₄ : P 4 ↔ 2 * x + -y + -z < 0 := by norm_num [P, ray, Ray.dot, v4]
  have p₅ : P 5 ↔ -x - k < 0 := by norm_num [P, ray, Ray.dot, v5]
  rw [show (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} by decide]
  by_cases h₀ : x < 0 <;> by_cases h₁ : x + -y < 0 <;> by_cases h₂ : y < 0 <;>
    by_cases h₃ : z < 0 <;> by_cases h₄ : 2 * x + -y + -z < 0 <;>
    by_cases h₅ : -x - k < 0
  all_goals
    first
    | omega
    | simp only [Finset.filter_insert, Finset.filter_singleton, p₀, p₁, p₂, p₃, p₄, p₅,
        ↓reduceIte, h₀, h₁, h₂, h₃, h₄, h₅]
      decide


end Uniruledness.AbelianCover
