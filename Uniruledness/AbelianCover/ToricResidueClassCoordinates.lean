import Mathlib.Tactic.LinearCombination
import Uniruledness.AbelianCover.ToricResidueCoefficientDimensions

/-!
# Class coordinates in the quotient of the constant boundary residues
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [Field K]

/-- The six constant residues expressed in the fan's ordered class basis
`P, Q, H`. -/
def toricResidueClassCoordinates : (Fin 6 → K) →ₗ[K] (Fin 3 → K) where
  toFun d := ![-2 * d 0 + d 2 + d 3 + d 4, d 0 + d 1 - d 3 - d 4,
    -d 1 + d 3 + d 4 + d 5]
  map_add' d e := by
    funext j
    fin_cases j <;> simp <;> ring
  map_smul' t d := by
    funext j
    fin_cases j <;> simp <;> ring

/-- Representatives of `P, Q, H` use the second, third and sixth
boundary directions. -/
def toricResidueClassLift (v : Fin 3 → K) : Fin 6 → K :=
  ![0, v 1, v 0, 0, 0, v 1 + v 2]

theorem toricResidueClassCoordinates_lift (v : Fin 3 → K) :
    toricResidueClassCoordinates K (toricResidueClassLift K v) = v := by
  funext j
  fin_cases j <;> simp [toricResidueClassCoordinates, toricResidueClassLift]

theorem toricResidueClassCoordinates_kernel :
    (toricResidueClassCoordinates K).ker = (toricConstantResidueMap K).range := by
  ext d
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    have hP : -2 * d 0 + d 2 + d 3 + d 4 = 0 := congrFun h 0
    have hQ : d 0 + d 1 - d 3 - d 4 = 0 := congrFun h 1
    have hH : -d 1 + d 3 + d 4 + d 5 = 0 := congrFun h 2
    refine ⟨![d 0, d 2, d 3], ?_⟩
    funext a
    fin_cases a <;> simp [toricConstantResidueMap, ray, v0, v1, v2, v3, v4, v5]
    · linear_combination -hP - hQ
    · linear_combination -hP
    · linear_combination -hQ - hH
  · rintro ⟨v, rfl⟩
    funext j
    fin_cases j <;> simp [toricResidueClassCoordinates, toricConstantResidueMap, ray, v0, v1,
      v2, v3, v4, v5] <;> ring

/-- The quotient by constant logarithmic residues has the specified
`P, Q, H` coordinates. -/
def toricResidueClassQuotientEquiv :
    ((Fin 6 → K) ⧸ (toricConstantResidueMap K).range) ≃ₗ[K] (Fin 3 → K) :=
  (Submodule.quotEquivOfEq _ _ (toricResidueClassCoordinates_kernel K).symm).trans
    ((toricResidueClassCoordinates K).quotKerEquivOfSurjective fun v =>
      ⟨toricResidueClassLift K v, toricResidueClassCoordinates_lift K v⟩)

end

end Uniruledness.AbelianCover
