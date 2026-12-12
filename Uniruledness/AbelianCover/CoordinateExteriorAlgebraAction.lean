import Uniruledness.AbelianCover.ClosedCoordinateTwoFormPowers
import Uniruledness.AbelianCover.ExteriorOffDiagonalWedge

/-!
# The exterior algebra action on coordinate differential forms
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap
open scoped BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℝ] ℝ

/-- A family of alternating forms, indexed by degree. -/
abbrev coordinateFormFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (n : ℕ) → Form E n

private def wedgeOneOperator (θ : E →L[ℝ] ℝ) :
    Module.End ℝ (coordinateFormFamily E) where
  toFun β
    | 0 => 0
    | n + 1 => coordinateWedgeOne θ (β n)
  map_add' β γ := by
    funext n
    cases n with
    | zero => exact (zero_add 0).symm
    | succ n => exact coordinateWedgeOne_add_right θ (β n) (γ n)
  map_smul' c β := by
    funext n
    cases n with
    | zero => exact (smul_zero c).symm
    | succ n => exact coordinateWedgeOne_smul_right c θ (β n)

private def wedgeOneGenerator : (E →L[ℝ] ℝ) →ₗ[ℝ] Module.End ℝ (coordinateFormFamily E) where
  toFun := wedgeOneOperator
  map_add' θ φ := by
    ext β : 1
    funext n
    cases n with
    | zero => exact (zero_add 0).symm
    | succ n => exact coordinateWedgeOne_add_left θ φ (β n)
  map_smul' c θ := by
    ext β : 1
    funext n
    cases n with
    | zero => exact (smul_zero c).symm
    | succ n => exact coordinateWedgeOne_smul_left c θ (β n)

private theorem wedgeOneGenerator_square (θ : E →L[ℝ] ℝ) :
    wedgeOneGenerator θ * wedgeOneGenerator θ = 0 := by
  ext β : 1
  funext n
  rcases n with _ | _ | n
  · rfl
  · change coordinateWedgeOne θ (0 : Form E 0) = 0
    simpa only [smul_zero, zero_smul] using
      coordinateWedgeOne_smul_right (0 : ℝ) θ (0 : Form E 0)
  · exact coordinateWedgeOne_self θ (β n)

/-- Exterior-algebra multiplication acts on forms by successive wedges.
The defining square-zero relation is the vanishing of a repeated covector. -/
def coordinateExteriorAction :
    ExteriorAlgebra ℝ (E →L[ℝ] ℝ) →ₐ[ℝ] Module.End ℝ (coordinateFormFamily E) :=
  ExteriorAlgebra.lift ℝ ⟨wedgeOneGenerator, wedgeOneGenerator_square⟩

/-- A covector generator acts by the actual coordinate wedge. -/
theorem coordinateExteriorAction_ι (θ : E →L[ℝ] ℝ) (β : coordinateFormFamily E) (n : ℕ) :
    coordinateExteriorAction (ExteriorAlgebra.ι ℝ θ) β (n + 1) =
      coordinateWedgeOne θ (β n) := by
  rw [coordinateExteriorAction, ExteriorAlgebra.lift_ι_apply]
  rfl

/-- The product of two covector generators acts by wedging their
decomposable alternating two-form. -/
theorem coordinateExteriorAction_pair (θ φ : E →L[ℝ] ℝ) (β : coordinateFormFamily E) (n : ℕ) :
    coordinateExteriorAction (exteriorCovectorPair θ φ) β (n + 2) =
      coordinateWedgeTwo (coordinateWedgeOne θ (ofSubsingleton ℝ E ℝ 0 φ)) (β n) := by
  have hPair : exteriorCovectorPair θ φ = ExteriorAlgebra.ι ℝ θ * ExteriorAlgebra.ι ℝ φ := by
    simp [exteriorCovectorPair, ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]
  rw [hPair, map_mul]
  change coordinateExteriorAction (ExteriorAlgebra.ι ℝ θ)
    (coordinateExteriorAction (ExteriorAlgebra.ι ℝ φ) β) ((n + 1) + 1) = _
  rw [coordinateExteriorAction_ι, coordinateExteriorAction_ι, coordinateWedgeTwo_decomposable]

/-- A linear combination of covector pairs acts by the wedge of the
same linear combination of alternating two-forms. -/
theorem coordinateExteriorAction_sum_pairs {I : Type*} (s : Finset I)
    (θ φ : I → E →L[ℝ] ℝ) (c : I → ℝ) (β : coordinateFormFamily E) (n : ℕ) :
    coordinateExteriorAction
        (∑ i ∈ s, c i • exteriorCovectorPair (θ i) (φ i)) β (n + 2) =
      coordinateWedgeTwo (∑ i ∈ s, c i • coordinateWedgeOne (θ i)
        (ofSubsingleton ℝ E ℝ 0 (φ i))) (β n) := by
  change _ = coordinateWedgeTwoLinearLeft (β n) _
  simp only [_root_.map_sum, LinearMap.sum_apply, Finset.sum_apply, map_smul, LinearMap.smul_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [coordinateExteriorAction_pair]
  rfl

/-- Wedge powers are the repeated action of an exterior-algebra element
that represents multiplication by the given two-form. -/
theorem coordinateExteriorAction_pow_apply
    (W : ExteriorAlgebra ℝ (E →L[ℝ] ℝ)) (η : Form E 2)
    (hW : ∀ (γ : coordinateFormFamily E) n, coordinateExteriorAction W γ (n + 2) =
      coordinateWedgeTwo η (γ n))
    (β : coordinateFormFamily E) (hβ : β 0 = constOfIsEmpty ℝ E (Fin 0) 1) (k : ℕ) :
    coordinateExteriorAction (W ^ k) β (2 * k) = coordinateTwoFormPower η k := by
  induction k with
  | zero =>
    rw [pow_zero, map_one]
    exact hβ
  | succ k ih =>
    rw [pow_succ', map_mul]
    change coordinateExteriorAction W (coordinateExteriorAction (W ^ k) β) (2 * k + 2) = _
    rw [hW, ih]
    rfl

/-- An identity in the exterior algebra between a mixed top wedge and
a multiple of a pure top wedge yields the same identity for alternating forms. -/
theorem coordinateWedgeTwo_mul_power_eq_of_exterior
    (R W : ExteriorAlgebra ℝ (E →L[ℝ] ℝ)) (ρ η : Form E 2)
    (hR : ∀ (γ : coordinateFormFamily E) n, coordinateExteriorAction R γ (n + 2) =
      coordinateWedgeTwo ρ (γ n))
    (hW : ∀ (γ : coordinateFormFamily E) n, coordinateExteriorAction W γ (n + 2) =
      coordinateWedgeTwo η (γ n)) (k m : ℕ) (c : ℝ)
    (h : m • (R * W ^ k) = c • W ^ (k + 1)) :
    m • coordinateWedgeTwo ρ (coordinateTwoFormPower η k) = c • coordinateTwoFormPower η (k + 1) := by
  let β : coordinateFormFamily E := fun n => match n with
    | 0 => constOfIsEmpty ℝ E (Fin 0) 1
    | _ + 1 => 0
  have hPow (l : ℕ) := coordinateExteriorAction_pow_apply W η hW β rfl l
  have hEval := congrArg (fun X : ExteriorAlgebra ℝ (E →L[ℝ] ℝ) =>
    coordinateExteriorAction X β (2 * k + 2)) h
  simp only [map_nsmul, map_smul, map_mul] at hEval
  change m • coordinateExteriorAction R (coordinateExteriorAction (W ^ k) β) (2 * k + 2) =
    c • coordinateExteriorAction (W ^ (k + 1)) β (2 * (k + 1)) at hEval
  rw [hR, hPow k, hPow (k + 1)] at hEval
  exact hEval

end

end Uniruledness.AbelianCover
