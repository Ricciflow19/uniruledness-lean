import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Three independent coordinates cannot be functions of the base of the line family
-/

namespace Uniruledness.AbelianCover

open Algebra Cardinal

noncomputable section

universe u

variable (K E : Type u) [Field K] [Field E]

/-- Passing from polynomials to their fraction field preserves the
transcendence degree of the rational-function field. -/
theorem ratFunc_trdeg_eq_one : trdeg K (RatFunc K) = 1 := by
  letI : Algebra.IsAlgebraic (Polynomial K) (RatFunc K) :=
    IsLocalization.isAlgebraic (RatFunc K) (nonZeroDivisors (Polynomial K))
  letI : FaithfulSMul (Polynomial K) (RatFunc K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RatFunc.algebraMap_injective K)
  have h := trdeg_add_eq K (Polynomial K) (A := RatFunc K)
  rw [Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero] at h
  exact h.symm

variable [Algebra (RatFunc K) E] [FiniteDimensional (RatFunc K) E]
  [Algebra K E] [IsScalarTower K (RatFunc K) E]

/-- The parameter field for the rational-curve family has transcendence
degree two over the ground field. -/
theorem rationalLineBase_trdeg_eq_two : trdeg K (RatFunc E) = 2 := by
  have hE := trdeg_add_eq K (RatFunc K) (A := E)
  rw [ratFunc_trdeg_eq_one, trdeg_eq_zero, add_zero] at hE
  have h := trdeg_add_eq K E (A := RatFunc E)
  rw [← hE, ratFunc_trdeg_eq_one] at h
  exact h.symm.trans (by norm_num)

/-- The three independent affine coordinates of the covered chart
cannot all come from the coefficient field of the rational-line family. -/
theorem not_injective_affineThree_to_rationalLineBase
    (g : MvPolynomial (Fin 3) K →ₐ[K] RatFunc E) : ¬ Function.Injective g := by
  intro hg
  have h := trdeg_le_of_injective g hg
  rw [rationalLineBase_trdeg_eq_two K E, MvPolynomial.trdeg_of_isDomain] at h
  exact (by norm_num : ¬ ((3 : ℕ) : Cardinal.{u}) ≤ 2)
    (by simpa only [Cardinal.mk_fin, Cardinal.lift_natCast] using h)

end

end Uniruledness.AbelianCover
