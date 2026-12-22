import Uniruledness.AppendixA.ChartGeneration
import Uniruledness.AppendixA.ToricVertexMonomials

/-!
# Generating sections of the three nef toric basis bundles
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

/-- The integral Cartier basis P, Q, H, represented by invariant divisors. -/
def toricNefBasisDivisor (k : Fin 3) : InvariantDivisor :=
  liftCoordinates ⟨if k = 0 then 1 else 0, if k = 1 then 1 else 0, if k = 2 then 1 else 0⟩

/-- The weight giving a section equal to one in the indicated vertex frame. -/
def toricNefBasisVertexWeight (k : Fin 3) (i : MaximalChart) : Character :=
  -divisorLocalCharacter (toricNefBasisDivisor k) i

/-- The weight whose section is the first coordinate along an edge. -/
def toricNefBasisEdgeWeight (k : Fin 3) (i : MaximalChart) (r : Fin 3) : Character :=
  toricNefBasisVertexWeight k i + dualCharacter i r

/-- Feasibility as a section of the corresponding toric Cartier divisor. -/
def toricNefBasisWeightFeasible (k : Fin 3) (w : Character) : Prop :=
  ∀ a : Fin 6, 0 ≤ toricNefBasisDivisor k a + rayPairing a w

instance (k : Fin 3) (w : Character) : Decidable (toricNefBasisWeightFeasible k w) :=
  inferInstanceAs (Decidable (∀ a : Fin 6, 0 ≤ toricNefBasisDivisor k a + rayPairing a w))

/-- The three basis bundles have a global section which is a frame on
any prescribed vertex chart. -/
theorem toricNefBasisVertexWeight_feasible (k : Fin 3) (i : MaximalChart) :
    toricNefBasisWeightFeasible k (toricNefBasisVertexWeight k i) := by
  intro a
  have h : 0 ≤ divisorSlack (toricNefBasisDivisor k) i a := by
    apply (divisorSlack_nonneg_iff _).mpr
    rw [toricNefBasisDivisor,classCoordinates_lift]
    fin_cases k <;> decide
  simpa [toricNefBasisWeightFeasible,toricNefBasisVertexWeight,divisorSlack,sub_eq_add_neg] using h

set_option maxHeartbeats 1500000 in
/-- Each local affine coordinate is a ratio of two global sections of
one of the three nef basis bundles. This is an exact finite certificate
for joint immersion of the three linear systems. -/
theorem exists_toricNefBasisEdgeWeight_feasible (i : MaximalChart) (r : Fin 3) :
    ∃ k : Fin 3, toricNefBasisWeightFeasible k (toricNefBasisEdgeWeight k i r) := by
  fin_cases i <;> fin_cases r <;> decide

end Uniruledness.AbelianCover
