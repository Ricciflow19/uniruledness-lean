import Uniruledness.AbelianCover.NormalizationExceptionalWallComplexLift
import Uniruledness.AbelianCover.ToricExceptionalWallTransition

/-!
# Gluing the affine lifts of the normalization's exceptional wall
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev axis (z : ℂ) : V := ![0, 0, z]

private theorem exceptionalWallAxis_coordinates (e : Fin 2) (z : ℂ) :
    wallComplexAffineAxis 0 e z = axis z := by
  have hAxis : wallAxis 0 e = 2 := by fin_cases e <;> decide
  funext k
  rw [wallComplexAffineAxis_apply, hAxis]
  fin_cases k <;> simp

private theorem exceptionalWallTransition_axis (z : ℂ) :
    toricExceptionalWallTransition (axis z) = axis z⁻¹ := by
  simp [toricExceptionalWallTransition]

theorem exceptionalWallBase_left (z : ℂ) :
    exceptionalWallBaseParametrization 0 z = toricComplexVertexMap 4 (axis z) := by
  change toricComplexVertexMap (wallChart 0 0) (wallComplexAffineAxis 0 0 z) = _
  rw [show wallChart 0 0 = 4 by decide, exceptionalWallAxis_coordinates]

theorem exceptionalWallBase_right (z : ℂ) :
    exceptionalWallBaseParametrization 1 z = toricComplexVertexMap 5 (axis z) := by
  change toricComplexVertexMap (wallChart 0 1) (wallComplexAffineAxis 0 1 z) = _
  rw [show wallChart 0 1 = 5 by decide, exceptionalWallAxis_coordinates]

/-- The two affine complex lifts agree by inversion on their overlap. -/
theorem normalizationExceptionalWallAffineLift_inv (z : ℂ) (hz : z ≠ 0) :
    normalizationExceptionalWallAffineLift 0 z = normalizationExceptionalWallAffineLift 1 z⁻¹ := by
  apply Subtype.ext
  apply Prod.ext
  · change (exceptionalWallBaseParametrization 0 z).val = (exceptionalWallBaseParametrization 1 z⁻¹).val
    apply congrArg (Subtype.val : toricComplexPoints → _)
    rw [exceptionalWallBase_left, exceptionalWallBase_right, ← exceptionalWallTransition_axis]
    exact toricExceptionalWallTransition_vertexMap (axis z) hz
  · rfl

end

end Uniruledness.AbelianCover
