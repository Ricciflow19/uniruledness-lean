import Mathlib.Tactic.FieldSimp
import Uniruledness.AbelianCover.BranchKummerFiber
import Uniruledness.AbelianCover.ExplicitToricKummerDegree
import Uniruledness.AppendixA.ToricSectionWeilDivisors

/-!
# The generic character algebra of every explicit toric branch chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private noncomputable def hBranchTransition (i : MaximalChart) : (toricScheme K).functionFieldˣ :=
  toricFunctionFieldTransition K (divisorUnitCocycle K (boundaryDivisor 5)) i 0

theorem hBranchFunctionFieldValue_changeChart (i : MaximalChart) (b : Fin 4) :
    hBranchFunctionFieldValue K i b =
      (hBranchTransition K i : (toricScheme K).functionField) * hBranchFunctionFieldValue K 0 b := by
  let c := divisorUnitCocycle K (boundaryDivisor 5)
  let σ : c.Section := (ToricUnitCocycle.divisorSectionEquiv (R := K) (boundaryDivisor 5)).symm
    (hBranchSection K b)
  exact (sectionCoordinates_compatible_in_functionField K σ i 0).symm

theorem hBranchFunctionFieldValue_ne_zero (i : MaximalChart) (b : Fin 4) :
    hBranchFunctionFieldValue K i b ≠ 0 := by
  rw [hBranchFunctionFieldValue_changeChart]
  exact mul_ne_zero (hBranchTransition K i).ne_zero (hBranchFunctionFieldValue_first_ne_zero K b)

/-- The section ratios in the function field are independent of the
chosen toric frame. -/
theorem hBranchRatio_eq_localQuotient (i : MaximalChart) (j : Fin 3) :
    hBranchRatio K j = hBranchFunctionFieldValue K i j.castSucc / hBranchFunctionFieldValue K i 3 := by
  rw [hBranchRatio, hBranchFunctionFieldValue_changeChart K i j.castSucc,
    hBranchFunctionFieldValue_changeChart K i 3]
  have hu := (hBranchTransition K i).ne_zero
  have hv := hBranchFunctionFieldValue_first_ne_zero K 3
  field_simp <;> ring

/-- Each maximal chart gives the same character algebra after passage to
the function field. -/
noncomputable def hBranchGenericFiberEquiv [CharZero (toricScheme K).functionField]
    (i : MaximalChart) {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    BranchAlgebra (hBranchFunctionFieldValue K i) ≃ₐ[(toricScheme K).functionField]
      KummerField (hBranchRatio K) :=
  branchAlgebraKummerFiberEquiv (hBranchFunctionFieldValue K i)
    (hBranchFunctionFieldValue_ne_zero K i 3) (hBranchRatio K) (hBranchRatio_ne_zero K)
    (fun j => (eq_div_iff (hBranchFunctionFieldValue_ne_zero K i 3)).mp (hBranchRatio_eq_localQuotient K i j))
    hζ (hBranchRatio_degree27 K hζ)

end Uniruledness.AbelianCover
