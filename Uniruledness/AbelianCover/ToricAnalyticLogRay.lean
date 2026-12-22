import Uniruledness.AbelianCover.ToricAnalyticRegularLaurent
import Uniruledness.AbelianCover.ToricStandardLogResidues

/-!
# Analytic and algebraic ray pairings in the common logarithmic frame
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- Contraction of common logarithmic coefficients with a toric ray. -/
def toricAnalyticLogRay (a : Fin 6) : V →L[ℂ] ℂ :=
  ((ray a).x : ℂ) • ContinuousLinearMap.proj 0 +
    ((ray a).y : ℂ) • ContinuousLinearMap.proj 1 +
    ((ray a).z : ℂ) • ContinuousLinearMap.proj 2

@[simp]
theorem toricAnalyticLogRay_apply (a : Fin 6) (v : V) :
    toricAnalyticLogRay a v = ((ray a).x : ℂ) * v 0 + ((ray a).y : ℂ) * v 1 + ((ray a).z : ℂ) * v 2 :=
  rfl

private theorem toricAnalyticLogRay_character (a : Fin 6) (m : Character) :
    toricAnalyticLogRay a (fun u => (m u : ℂ)) = (rayPairing a m : ℂ) := by
  simp only [toricAnalyticLogRay_apply, rayPairing, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_add, Int.cast_mul]

/-- Write ordinary covector coefficients in the global toric logarithmic basis. -/
def toricAnalyticLogCoordinates (i : MaximalChart) (x v : V) : V :=
  ∑ j : Fin 3, (x j * v j) • (fun r => (dualCharacter i j r : ℂ))

theorem toricAnalyticLogRay_logCoordinates (i : MaximalChart) (j : Fin 3) (x v : V) :
    toricAnalyticLogRay (chartFacet i j) (toricAnalyticLogCoordinates i x v) = x j * v j := by
  simp only [toricAnalyticLogCoordinates, map_sum, map_smul, toricAnalyticLogRay_character, dualCharacter_pairing]
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hr
    simp [hr]
  · simp

/-- The ordinary coefficients of a holomorphic covector yield a regular
logarithmic vector on every actual toric intersection. -/
theorem toricAnalyticRegularLogCoefficients_logCoordinates (i : MaximalChart) (J : Finset MaximalChart)
    {v : V → V} (hv : DifferentiableOn ℂ v (puncturedCoordinates (toricCechPuncturedCoordinates i J))) :
    toricAnalyticRegularLogCoefficients toricAnalyticLogRay i J
      (fun x => toricAnalyticLogCoordinates i x (v x)) := by
  refine ⟨?_, fun t => ⟨fun x => v x t, (differentiableOn_pi.mp hv) t, fun x _ => ?_⟩⟩
  · unfold toricAnalyticLogCoordinates
    apply DifferentiableOn.fun_sum
    intro j _
    exact (((ContinuousLinearMap.proj j : V →L[ℂ] ℂ).differentiable.differentiableOn).mul
      ((differentiableOn_pi.mp hv) j)).smul_const _
  · exact toricAnalyticLogRay_logCoordinates i t x (v x)

end

end Uniruledness.AbelianCover
