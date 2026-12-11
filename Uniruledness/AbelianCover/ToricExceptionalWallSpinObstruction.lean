import Uniruledness.AbelianCover.ExceptionalWallSpinObstruction
import Uniruledness.AbelianCover.ToricExceptionalWallRealDerivative

/-!
# The exceptional-wall derivative loop does not lift to Spin
-/

namespace Uniruledness.AbelianCover

open CliffordAlgebra

noncomputable section

private abbrev Q := exceptionalWallQuadraticForm
private abbrev e := exceptionalWallRealBasis

/-- The diagonal Jacobian on the equator admits no continuous periodic
lift to the real Spin group. -/
theorem toricExceptionalWallDerivative_no_periodicSpinLift :
    letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
    ¬ ∃ s : ℝ → CliffordAlgebra Q, Continuous s ∧ Function.Periodic s 1 ∧
      (∀ t, s t ∈ spinGroup Q) ∧
      ∀ (t : ℝ) (i : Fin 3) (j : Fin 2), s t * ι Q (e (i, j)) * star (s t) =
        ι Q (exceptionalWallRealCoordinates
          (toricExceptionalWallDerivative (exceptionalWallCircle t) (exceptionalWallComplexAxis (i, j)))) := by
  letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
  rintro ⟨s, hCont, hPeriod, hSpin, hLift⟩
  have hPlane (i : Fin 3) : Q.IsOrtho (e (i, 0)) (e (i, 1)) :=
    exceptionalWallRealBasis_orthogonal (fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd h))
  apply exceptionalWallSpinPath_no_periodicLift Q e exceptionalWallRealBasis_unit
    exceptionalWallRealBasis_orthogonal (fun i => e (i, 0)) (fun i => e (i, 1))
    (fun i => exceptionalWallRealBasis_unit (i, 0)) (fun i => exceptionalWallRealBasis_unit (i, 1)) hPlane
  refine ⟨s, hCont, hPeriod, hSpin, ?_⟩
  rintro t ⟨i, j⟩
  have h := hLift t i j
  rw [toricExceptionalWallDerivative_real_column] at h
  exact h.trans
    (exceptionalWallSpinPath_conjugation_axis Q e exceptionalWallRealBasis_unit
      exceptionalWallRealBasis_orthogonal t i j).symm

end

end Uniruledness.AbelianCover
