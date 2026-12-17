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

/-- The standard continuous parametrization of the exceptional-wall
equator. -/
def exceptionalWallUnitCirclePath : C(ℝ, Metric.sphere (0 : ℂ) 1) where
  toFun t := ⟨exceptionalWallCircle t, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact Complex.norm_exp_ofReal_mul_I _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold exceptionalWallCircle
    fun_prop

theorem exceptionalWallUnitCirclePath_periodic : Function.Periodic exceptionalWallUnitCirclePath 1 := by
  intro t
  apply Subtype.ext
  change exceptionalWallCircle (t + 1) = exceptionalWallCircle t
  have h : (((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) + 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [exceptionalWallCircle, h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rfl

/-- The derivative has no continuous Spin lift defined on the unit
circle in the wall overlap. -/
theorem toricExceptionalWallDerivative_no_circleSpinLift :
    letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
    ¬ ∃ s : C(Metric.sphere (0 : ℂ) 1, CliffordAlgebra Q),
      (∀ z, s z ∈ spinGroup Q) ∧
      ∀ (z : Metric.sphere (0 : ℂ) 1) (i : Fin 3) (j : Fin 2),
        s z * ι Q (e (i, j)) * star (s z) =
          ι Q (exceptionalWallRealCoordinates
            (toricExceptionalWallDerivative z.val (exceptionalWallComplexAxis (i, j)))) := by
  letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
  rintro ⟨s, hSpin, hAction⟩
  apply toricExceptionalWallDerivative_no_periodicSpinLift
  refine ⟨s ∘ exceptionalWallUnitCirclePath, s.continuous.comp exceptionalWallUnitCirclePath.continuous,
    fun t => congrArg s (exceptionalWallUnitCirclePath_periodic t), ?_, ?_⟩
  · intro t
    exact hSpin (exceptionalWallUnitCirclePath t)
  · intro t i j
    exact hAction (exceptionalWallUnitCirclePath t) i j

end

end Uniruledness.AbelianCover
