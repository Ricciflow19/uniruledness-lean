import Uniruledness.AbelianCover.ToricAnalyticBranchFrame

/-!
# The negative H twist in the analytic branch frames
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev twist (k : ℤ) := liftCoordinates ⟨0, 0, -k⟩

set_option backward.isDefEq.respectTransparency false in
/-- The frame change for the branch divisor is the inverse of the
unit used to transport the branch polynomials. -/
theorem toricComplexDivisorFrameChange_branch (i j : MaximalChart) (z w : V)
    (h : toricComplexVertexMap i z = toricComplexVertexMap j w) :
    toricComplexDivisorFrameChange (boundaryDivisor 5) i j z =
      (toricComplexBranchFrameChange i j z)⁻¹ := by
  obtain ⟨e, he, _⟩ := toricComplexVertexMap_exists_overlapEvaluation i j z w h
  rw [(toricComplexDivisorFrameChange_eq_evaluation (boundaryDivisor 5) i j z e he).2,
    (toricComplexBranchFrameChange_eq_evaluation i j z e he).2]
  rfl

set_option maxHeartbeats 10500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The quotient by a character frame transforms by the Cartier unit
of the corresponding negative H twist. -/
theorem toricComplexDivisorFrameChange_negativeH (k : ℕ) (i j : MaximalChart) (z w : V)
    (h : toricComplexVertexMap i z = toricComplexVertexMap j w) :
    toricComplexDivisorFrameChange (twist (k : ℤ)) i j z =
      toricComplexBranchFrameChange i j z ^ k := by
  let m := toricComplexBranchFrameChange i j z
  have hNZ : m ≠ 0 := (toricComplexBranchFrameChange_spec i j z w h).2.1
  induction k with
  | zero =>
      have hD₀ : twist 0 = principalCharacterCoefficients 0 := by
        funext a
        fin_cases a <;> norm_num [liftCoordinates, principalCharacterCoefficients, twist]
      simp only [Nat.cast_zero, pow_zero, hD₀]
      exact toricComplexDivisorFrameChange_principal 0 i j z w h
  | succ k ih =>
      have hD : twist (k.succ : ℤ) + boundaryDivisor 5 = twist (k : ℤ) := by
        funext a
        fin_cases a <;> norm_num [liftCoordinates, boundaryDivisor, Pi.add_apply, twist] <;> omega
      have he := toricComplexDivisorFrameChange_add (twist (k.succ : ℤ)) (boundaryDivisor 5) i j z w h
      rw [hD, ih, toricComplexDivisorFrameChange_branch i j z w h] at he
      change m ^ k = toricComplexDivisorFrameChange (twist (k.succ : ℤ)) i j z * m⁻¹ at he
      rw [pow_succ, he, mul_assoc, inv_mul_cancel₀ hNZ, mul_one]

end

end Uniruledness.AbelianCover
