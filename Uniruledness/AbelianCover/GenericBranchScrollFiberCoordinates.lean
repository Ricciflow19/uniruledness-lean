import Mathlib.FieldTheory.RatFunc.Basic
import Uniruledness.AbelianCover.BranchCubicQuotient
import Uniruledness.AbelianCover.BranchScrollRingRecovery
import Uniruledness.AbelianCover.ExplicitBranchScrollCharts

/-!
# The actual first scroll chart over the generic parameter
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The four branch polynomials on the affine chart of a scroll fiber. -/
def branchScrollFiberPolynomial (a : Fin 4 → K × K) (i : Fin 4) : MvPolynomial (Fin 2) K :=
  branchScrollValue (branchScrollMapCoefficients MvPolynomial.C a)
    (MvPolynomial.X 1) 1 (MvPolynomial.X 0) i

abbrev BranchScrollFiberBaseOpen (a : Fin 4 → K × K) :=
  Localization.Away (branchScrollFiberPolynomial a 3)

/-- The branch sections on the base open where the fourth section is a unit. -/
def branchScrollLocalizedSection (a : Fin 4 → K × K) (i : Fin 4) : BranchScrollFiberBaseOpen a :=
  algebraMap (MvPolynomial (Fin 2) K) (BranchScrollFiberBaseOpen a) (branchScrollFiberPolynomial a i)

abbrev BranchScrollFiberCubicChart (a : Fin 4 → K × K) :=
  BranchCubicQuotient (branchScrollLocalizedSection a)

private def scrollVariableOrder : Fin 3 ≃ Option (Fin 2) where
  toFun := ![some 0, none, some 1]
  invFun := fun t => t.elim 1 (![0, 2] : Fin 2 → Fin 3)
  left_inv := by decide
  right_inv := by decide

private def scrollParameterPolynomialEquiv (K : Type*) [Field K] :
    MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 2) (Polynomial K) :=
  (MvPolynomial.renameEquiv K scrollVariableOrder).trans (MvPolynomial.optionEquivRight K (Fin 2))

/-- Regard the middle variable as a rational-function coefficient,
leaving the two affine coordinates of the generic fiber. -/
def branchScrollGenericFiberMap (K : Type*) [Field K] :
    MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 2) (RatFunc K) :=
  (MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K))).comp
    (scrollParameterPolynomialEquiv K).toRingHom

theorem branchScrollGenericFiberMap_injective (K : Type*) [Field K] :
    Function.Injective (branchScrollGenericFiberMap K) :=
  (MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).comp
    (scrollParameterPolynomialEquiv K).injective

private theorem branchScrollGenericFiberMap_variables (K : Type*) [Field K] (i : Fin 3) :
    branchScrollGenericFiberMap K (MvPolynomial.X i) =
      ![MvPolynomial.X 0, MvPolynomial.C (algebraMap (Polynomial K) (RatFunc K) Polynomial.X),
        MvPolynomial.X 1] i := by
  fin_cases i <;> simp [branchScrollGenericFiberMap, scrollParameterPolynomialEquiv,
    MvPolynomial.renameEquiv_apply, scrollVariableOrder, MvPolynomial.optionEquivRight_X_none,
    MvPolynomial.optionEquivRight_X_some]

/-- Restricting each original toric branch section to the generic
scroll fiber gives the corresponding explicit two-variable polynomial. -/
theorem hBranchSection_zero_genericFiberMap (K : Type*) [Field K] [CharZero K] (i : Fin 4) :
    branchScrollGenericFiberMap K (maximalChartRingEquiv K 0 ((hBranchSection K i).onChart 0)) =
      branchScrollFiberPolynomial (branchScrollForward (algebraMap (Polynomial K) (RatFunc K) Polynomial.X)) i := by
  have h (t : RatFunc K) :
      branchScrollForward (MvPolynomial.C t : MvPolynomial (Fin 2) (RatFunc K)) =
        branchScrollMapCoefficients MvPolynomial.C (branchScrollForward t) := by
    funext j
    fin_cases j <;> simp [branchScrollForward, branchScrollMapCoefficients, map_ofNat]
  rw [hBranchSection_map_chartValue]
  simp only [branchScrollGenericFiberMap_variables]
  rw [(hBranchChartValue_standardCharts i _).1]
  change branchScrollValue (branchScrollForward (MvPolynomial.C _)) (MvPolynomial.X 1) 1
    (MvPolynomial.X 0) i = _
  rw [h]
  rfl

/-- The image of the middle coordinate in any extension of the generic coefficient field. -/
def branchScrollParameterOver (K E : Type*) [Field K] [Field E] [Algebra (RatFunc K) E] : E :=
  algebraMap (RatFunc K) E (algebraMap (Polynomial K) (RatFunc K) Polynomial.X)

/-- The first polynomial chart with its middle coordinate evaluated at the generic parameter. -/
def branchScrollGenericFiberMapOver (K E : Type*) [Field K] [Field E] [Algebra (RatFunc K) E] :
    MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 2) E :=
  (MvPolynomial.map (algebraMap (RatFunc K) E)).comp (branchScrollGenericFiberMap K)

theorem branchScrollGenericFiberMapOver_injective (K E : Type*) [Field K] [Field E] [Algebra (RatFunc K) E] :
    Function.Injective (branchScrollGenericFiberMapOver K E) :=
  (MvPolynomial.map_injective _ (algebraMap (RatFunc K) E).injective).comp (branchScrollGenericFiberMap_injective K)

theorem branchScrollGenericFiberMapOver_algebraMap (K E : Type*) [Field K] [Field E]
    [Algebra (RatFunc K) E] [Algebra K E] [IsScalarTower K (RatFunc K) E] (x : K) :
    branchScrollGenericFiberMapOver K E (algebraMap K (MvPolynomial (Fin 3) K) x) =
      algebraMap K (MvPolynomial (Fin 2) E) x := by
  change MvPolynomial.map (algebraMap (RatFunc K) E)
    (MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K))
      (scrollParameterPolynomialEquiv K (algebraMap K (MvPolynomial (Fin 3) K) x))) = _
  rw [AlgEquiv.commutes,
    IsScalarTower.algebraMap_apply K (Polynomial K) (MvPolynomial (Fin 2) (Polynomial K)),
    IsScalarTower.algebraMap_apply K E (MvPolynomial (Fin 2) E)]
  simp only [MvPolynomial.algebraMap_eq, MvPolynomial.map_C, ← IsScalarTower.algebraMap_apply]

private theorem branchScrollFiberPolynomial_map {E : Type*} [Field E] (f : K →+* E)
    (t : K) (i : Fin 4) :
    MvPolynomial.map f (branchScrollFiberPolynomial (branchScrollForward t) i) =
      branchScrollFiberPolynomial (branchScrollForward (f t)) i := by
  fin_cases i <;> simp [branchScrollFiberPolynomial, branchScrollValue, branchScrollMapCoefficients,
    branchScrollForward, map_ofNat]

/-- The specialization of the actual toric branch sections commutes with extension
of the generic coefficient field. -/
theorem hBranchSection_zero_genericFiberMapOver (K E : Type*) [Field K] [CharZero K] [Field E]
    [Algebra (RatFunc K) E] (i : Fin 4) :
    branchScrollGenericFiberMapOver K E (maximalChartRingEquiv K 0 ((hBranchSection K i).onChart 0)) =
      branchScrollFiberPolynomial (branchScrollForward (branchScrollParameterOver K E)) i := by
  rw [branchScrollGenericFiberMapOver, RingHom.comp_apply, hBranchSection_zero_genericFiberMap,
    branchScrollFiberPolynomial_map]
  rfl

end

end Uniruledness.AbelianCover
