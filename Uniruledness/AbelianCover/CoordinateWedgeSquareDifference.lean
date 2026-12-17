import Uniruledness.AbelianCover.KahlerCoordinateScalarWedge

/-!
# Differences of squares of real two-forms
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap
open scoped BigOperators

noncomputable section

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype J] [DecidableEq J]

private abbrev Form (n : ℕ) := E [⋀^Fin n]→L[ℝ] ℝ

private def twoFormExterior (b : Module.Basis J ℝ E) (η : Form (E := E) 2) :
    ExteriorAlgebra ℝ (E →L[ℝ] ℝ) :=
  ∑ p : J × J, (η ![b p.1, b p.2] / 2) •
    exteriorCovectorPair (basisContinuousCovector b p.1) (basisContinuousCovector b p.2)

private theorem twoFormExterior_action (b : Module.Basis J ℝ E) (η : Form (E := E) 2)
    (β : coordinateFormFamily E) (n : ℕ) :
    coordinateExteriorAction (twoFormExterior b η) β (n + 2) = coordinateWedgeTwo η (β n) := by
  have h := coordinateExteriorAction_sum_pairs Finset.univ
    (fun p : J × J => basisContinuousCovector b p.1) (fun p => basisContinuousCovector b p.2)
    (fun p => η ![b p.1, b p.2] / 2) β n
  exact h.trans (congrArg (fun α => coordinateWedgeTwo α (β n)) (coordinateTwoForm_eq_basis_sum b η).symm)

/-- Successive wedges by two-forms commute in any finite-dimensional
real coordinate space. -/
theorem coordinateWedgeTwo_swap (b : Module.Basis J ℝ E) {n : ℕ}
    (η ξ : Form (E := E) 2) (β : Form (E := E) n) :
    coordinateWedgeTwo η (coordinateWedgeTwo ξ β) = coordinateWedgeTwo ξ (coordinateWedgeTwo η β) := by
  let A := twoFormExterior b η
  let B := twoFormExterior b ξ
  have hAB : Commute A B := by
    unfold A B twoFormExterior
    apply Commute.sum_left
    intro a _
    apply Commute.sum_right
    intro d _
    exact ((exteriorCovectorPair_commute _ _ _ _).smul_left _).smul_right _
  let γ : coordinateFormFamily E := fun k => if h : k = n then h.symm ▸ β else 0
  have hγ : γ n = β := by simp [γ]
  have h := congrArg (fun W : ExteriorAlgebra ℝ (E →L[ℝ] ℝ) => coordinateExteriorAction W γ (n + 2 + 2)) hAB.eq
  change coordinateExteriorAction (A * B) γ (n + 2 + 2) =
    coordinateExteriorAction (B * A) γ (n + 2 + 2) at h
  rw [map_mul, map_mul] at h
  change coordinateExteriorAction A (coordinateExteriorAction B γ) (n + 2 + 2) =
    coordinateExteriorAction B (coordinateExteriorAction A γ) (n + 2 + 2) at h
  simpa only [A, B, twoFormExterior_action, hγ] using h

/-- The difference of the squares is the wedge of the difference with
the degree-two part of the sum. -/
theorem coordinateTwoFormPower_two_sub (b : Module.Basis J ℝ E) (η ξ : Form (E := E) 2) :
    coordinateTwoFormPower η 2 - coordinateTwoFormPower ξ 2 =
      coordinateWedgeTwo (η - ξ) (coordinateTwoFormPower (η + ξ) 1) := by
  let U := constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)
  change coordinateWedgeTwo η (coordinateWedgeTwo η U) - coordinateWedgeTwo ξ (coordinateWedgeTwo ξ U) =
    coordinateWedgeTwoLinearLeft (coordinateWedgeTwoLinearLeft U (η + ξ)) (η - ξ)
  rw [map_add, map_sub]
  change _ = coordinateWedgeTwoLinearRight η (coordinateWedgeTwo η U + coordinateWedgeTwo ξ U) -
    coordinateWedgeTwoLinearRight ξ (coordinateWedgeTwo η U + coordinateWedgeTwo ξ U)
  rw [map_add, map_add]
  change _ = (coordinateWedgeTwo η (coordinateWedgeTwo η U) + coordinateWedgeTwo η (coordinateWedgeTwo ξ U)) -
    (coordinateWedgeTwo ξ (coordinateWedgeTwo η U) + coordinateWedgeTwo ξ (coordinateWedgeTwo ξ U))
  rw [coordinateWedgeTwo_swap b η ξ U]
  abel

end

end Uniruledness.AbelianCover
