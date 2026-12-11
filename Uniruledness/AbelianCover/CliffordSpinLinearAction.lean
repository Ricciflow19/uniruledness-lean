import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-!
# The linear action of the real Spin group
-/

namespace Uniruledness.AbelianCover

open CliffordAlgebra

noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)

private theorem cliffordSpin_conjugate_mem_range (a : spinGroup Q) (v : M) :
    (a : CliffordAlgebra Q) * ι Q v * star (a : CliffordAlgebra Q) ∈ LinearMap.range (ι Q) := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have h := spinGroup.conjAct_smul_ι_mem_range_ι
    (x := spinGroup.toUnits (Q := Q) a) a.property v
  rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] at h
  change (a : CliffordAlgebra Q) * ι Q v * (↑a⁻¹ : CliffordAlgebra Q) ∈ LinearMap.range (ι Q) at h
  rwa [← spinGroup.star_eq_inv, spinGroup.coe_star] at h

private def cliffordSpinConjugationInRange (a : spinGroup Q) : M →ₗ[ℝ] LinearMap.range (ι Q) :=
  (((LinearMap.mulRight ℝ (star (a : CliffordAlgebra Q))).comp
    (LinearMap.mulLeft ℝ (a : CliffordAlgebra Q))).comp (ι Q)).codRestrict
      (LinearMap.range (ι Q)) (cliffordSpin_conjugate_mem_range Q a)

/-- Restrict Clifford conjugation by a Spin element to the vector
subspace. -/
def cliffordSpinLinearAction (hι : Function.Injective (ι Q)) (a : spinGroup Q) : M →ₗ[ℝ] M :=
  (LinearEquiv.ofInjective (ι Q) hι).symm.toLinearMap.comp (cliffordSpinConjugationInRange Q a)

theorem cliffordSpinLinearAction_ι (hι : Function.Injective (ι Q)) (a : spinGroup Q) (v : M) :
    ι Q (cliffordSpinLinearAction Q hι a v) =
      (a : CliffordAlgebra Q) * ι Q v * star (a : CliffordAlgebra Q) := by
  let E := LinearEquiv.ofInjective (ι Q) hι
  let w := cliffordSpinConjugationInRange Q a v
  exact congrArg (Subtype.val : LinearMap.range (ι Q) → CliffordAlgebra Q) (E.apply_symm_apply w)

theorem cliffordSpinLinearAction_mul (hι : Function.Injective (ι Q)) (a b : spinGroup Q) :
    cliffordSpinLinearAction Q hι (a * b) =
      (cliffordSpinLinearAction Q hι a).comp (cliffordSpinLinearAction Q hι b) := by
  ext v
  apply hι
  change ι Q (cliffordSpinLinearAction Q hι (a * b) v) =
    ι Q (cliffordSpinLinearAction Q hι a (cliffordSpinLinearAction Q hι b v))
  simp only [cliffordSpinLinearAction_ι, Submonoid.coe_mul, star_mul, mul_assoc]

theorem cliffordSpinLinearAction_one (hι : Function.Injective (ι Q)) :
    cliffordSpinLinearAction Q hι 1 = LinearMap.id := by
  ext v
  apply hι
  change ι Q (cliffordSpinLinearAction Q hι 1 v) = ι Q v
  simp [cliffordSpinLinearAction_ι]

/-- The action on vectors preserves the quadratic form. -/
theorem cliffordSpinLinearAction_preserves (hι : Function.Injective (ι Q)) (a : spinGroup Q) (v : M) :
    Q (cliffordSpinLinearAction Q hι a v) = Q v := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let u : CliffordAlgebra Q := a
  have hL : star u * u = 1 := spinGroup.coe_star_mul_self a
  have hR : u * star u = 1 := spinGroup.coe_mul_star_self a
  have hComm : Commute (algebraMap ℝ (CliffordAlgebra Q) (Q v)) u := Algebra.commutes _ _
  apply FaithfulSMul.algebraMap_injective ℝ (CliffordAlgebra Q)
  rw [← ι_sq_scalar, cliffordSpinLinearAction_ι]
  change (u * ι Q v * star u) * (u * ι Q v * star u) = algebraMap ℝ (CliffordAlgebra Q) (Q v)
  calc
    _ = u * ι Q v * (star u * u) * ι Q v * star u := by simp only [mul_assoc]
    _ = u * algebraMap ℝ (CliffordAlgebra Q) (Q v) * star u := by
      rw [hL, mul_one, mul_assoc u, ι_sq_scalar]
    _ = _ := by rw [← hComm.eq, mul_assoc, hR, mul_one]

/-- The induced linear isometry of the quadratic space. -/
def cliffordSpinIsometry (hι : Function.Injective (ι Q)) (a : spinGroup Q) : Q.IsometryEquiv Q where
  toLinearEquiv := LinearEquiv.ofLinear (cliffordSpinLinearAction Q hι a) (cliffordSpinLinearAction Q hι a⁻¹)
    (by rw [← cliffordSpinLinearAction_mul, mul_inv_cancel, cliffordSpinLinearAction_one])
    (by rw [← cliffordSpinLinearAction_mul, inv_mul_cancel, cliffordSpinLinearAction_one])
  map_app' := cliffordSpinLinearAction_preserves Q hι a

end

end Uniruledness.AbelianCover
