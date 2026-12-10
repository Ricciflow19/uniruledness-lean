import Mathlib.Analysis.Complex.Basic
import Uniruledness.AbelianCover.CoverCoordinateSplitting

/-!
# The real coefficient form of the algebraic cotangent coordinates
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

private abbrev RealCoordinates := (Fin 3 → ℝ) × characterAugmentation ℝ
private abbrev ComplexAugmentation := (characterAugmentation ℂ).restrictScalars ℝ
private abbrev ComplexCoordinates := (Fin 3 → ℂ) × characterAugmentation ℂ

private def ofRealAugmentation (u : characterAugmentation ℝ) : ComplexAugmentation := by
  refine ⟨fun i => (u.val i : ℂ), ?_⟩
  change (∑ i : CoverCharacter, (u.val i : ℂ)) = 0
  rw [← Complex.ofReal_sum]
  exact_mod_cast u.property

/-- The real base and exceptional coefficients embed in the complex ones. -/
def realCotangentCoordinatesInclusion :
    RealCoordinates →ₗ[ℝ] ((Fin 3 → ℂ) × ComplexAugmentation) where
  toFun v := (fun i => (v.1 i : ℂ), ofRealAugmentation v.2)
  map_add' u v := by
    apply Prod.ext
    · funext i
      exact Complex.ofReal_add _ _
    · apply Subtype.ext
      funext i
      exact Complex.ofReal_add _ _
  map_smul' a u := by
    apply Prod.ext
    · funext i
      exact Complex.ofReal_mul _ _
    · apply Subtype.ext
      funext i
      exact Complex.ofReal_mul _ _

theorem realCotangentCoordinatesInclusion_injective :
    Function.Injective realCotangentCoordinatesInclusion := by
  intro a b h
  apply Prod.ext
  · funext i
    apply Complex.ofReal_injective
    exact congrArg (fun v : (Fin 3 → ℂ) × ComplexAugmentation => v.1 i) h
  · apply Subtype.ext
    funext i
    apply Complex.ofReal_injective
    exact congrArg (fun v : (Fin 3 → ℂ) × ComplexAugmentation => v.2.val i) h

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

/-- The real form obtained by requiring real coefficients in the
chosen base and exceptional algebraic Chern coordinates. -/
def cotangentRealCoordinateForm (e : ComplexCoordinates ≃ₗ[ℂ] W) : Submodule ℝ W :=
  ((e.toLinearMap.restrictScalars ℝ).comp realCotangentCoordinatesInclusion).range

/-- The real coefficient form has dimension 29 over the reals. -/
theorem cotangentRealCoordinateForm_finrank (e : ComplexCoordinates ≃ₗ[ℂ] W) :
    Module.finrank ℝ (cotangentRealCoordinateForm e) = 29 := by
  let F := (e.toLinearMap.restrictScalars ℝ).comp realCotangentCoordinatesInclusion
  have hF : Function.Injective F := e.injective.comp realCotangentCoordinatesInclusion_injective
  change Module.finrank ℝ F.range = 29
  rw [← (LinearEquiv.ofInjective F hF).finrank_eq, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, characterAugmentation_finrank]

end

end Uniruledness.AbelianCover
