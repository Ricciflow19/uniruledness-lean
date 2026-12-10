import Uniruledness.AbelianCover.CechResidueConnectingLift
import Uniruledness.AbelianCover.ToricCartierChernResidues
import Uniruledness.AbelianCover.ToricUntwistedCechClassCoordinates

/-!
# The toric Cartier Chern class in class coordinates
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [Field K]

private abbrev trivialFrame : InvariantDivisor := liftCoordinates ⟨0, 0, -(0 : ℤ)⟩

private theorem trivialFrame_eq : trivialFrame = 0 := by
  funext a
  fin_cases a <;> decide

private def cartierChernCycle (d : InvariantDivisor) :
    (toricRegularCotangentCechDOne K trivialFrame).ker :=
  ⟨toricCartierChernCochain K d, by
    rw [trivialFrame_eq]
    exact toricCartierChernCochain_closed K d⟩

/-- The ordinary Cartier Chern class with the untwisted frame
presented by the zero class coordinates. -/
def toricCartierChernClassInTrivialFrame (d : InvariantDivisor) :
    ToricRegularCotangentCechHOne K trivialFrame :=
  Submodule.Quotient.mk (cartierChernCycle K d)

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Cartier Chern class is represented by the negative boundary
coefficients in the residue quotient, with the orientation of the
chosen Čech coboundary. -/
theorem toricCartierChernClass_coordinates (d : InvariantDivisor) :
    toricUntwistedCotangentCechClassEquiv K (toricCartierChernClassInTrivialFrame K d) =
      toricResidueClassCoordinates K (fun a => -(d a : K)) := by
  let D₀ := toricLogCechDZero K trivialFrame
  let D₁ := toricLogCechDOne K trivialFrame
  let E₀ := toricBoundaryCechDZero K trivialFrame
  let R₀ := toricLogResidueCechRZero K
  let R₁ := toricLogResidueCechROne K
  let x := toricCartierChernLogLift K d
  let v : Fin 6 → K := fun a => -(d a : K)
  let w := toricConstantBoundaryCycles K v
  let c := cartierChernCycle K d
  have hR : R₀ x = w.val := by
    funext i a
    exact toricCartierChernLogLift_residue K d i a
  have hC : toricRegularCotangentFrameOne K c.val = D₀ x := by
    change toricRegularCotangentFrameOne K (toricCartierChernCochain K d) =
      toricLogCechDZero K trivialFrame x
    rw [trivialFrame_eq]
    exact toricCartierChernCochain_logBoundary K d
  have hZ : R₁ (D₀ x) = 0 := by
    exact (toricLogResidueCechRZero_comm K trivialFrame x).trans
      ((congrArg E₀ hR).trans w.property)
  let g := toricRegularCotangentCechHOneEquiv K 0 (le_refl 0)
  let e := toricCotangentFrameCechHOneEquiv K 0 (le_refl 0)
  let t := toricConstantBoundaryResidueQuotientEquiv K
  let q := toricResidueClassQuotientEquiv K
  have hLift := cechResidueConnectingEquiv_apply_lift D₀ D₁ E₀ R₀ R₁
    (toricLogResidueCechRZero_comm K trivialFrame)
    (toricLogCech_exact_one K 0 (le_refl 0)) (toricLogResidueCechRZero_surjective K) x hZ
  have hCech : e (g (Submodule.Quotient.mk c)) = Submodule.Quotient.mk w := by
    apply e.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have h₀ : (⟨R₀ x, LinearMap.mem_ker.mpr
        ((toricLogResidueCechRZero_comm K trivialFrame x).symm.trans hZ)⟩ : E₀.ker) = w :=
      Subtype.ext hR
    rw [h₀] at hLift
    change Submodule.Quotient.mk (toricRegularCotangentCechCyclesEquiv K trivialFrame c) =
      cechResidueConnectingEquiv D₀ D₁ E₀ R₀ R₁
        (toricLogResidueCechRZero_comm K trivialFrame)
        (toricLogCech_exact_one K 0 (le_refl 0)) (toricLogResidueCechRZero_surjective K)
        (Submodule.Quotient.mk w)
    rw [hLift]
    exact congrArg Submodule.Quotient.mk (Subtype.ext hC)
  have hQuot : t (Submodule.Quotient.mk v) = Submodule.Quotient.mk w := rfl
  change q (t.symm (e (g (Submodule.Quotient.mk c)))) = toricResidueClassCoordinates K v
  rw [hCech, ← hQuot, LinearEquiv.symm_apply_apply]
  simp only [q, toricResidueClassQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- In the chosen Čech orientation the three coordinates are the
negatives of the toric divisor's integer class coordinates. -/
theorem toricCartierChernClass_integralCoordinates (d : InvariantDivisor) :
    toricUntwistedCotangentCechClassEquiv K (toricCartierChernClassInTrivialFrame K d) =
      ![-((classCoordinates d).x : K), -((classCoordinates d).y : K), -((classCoordinates d).z : K)] := by
  rw [toricCartierChernClass_coordinates]
  funext j
  fin_cases j <;>
    simp [toricResidueClassCoordinates, classCoordinates, Int.cast_add, Int.cast_sub, Int.cast_mul] <;> ring

end

end Uniruledness.AbelianCover
