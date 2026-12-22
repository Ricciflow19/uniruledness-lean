import Uniruledness.AbelianCover.ProperIntegralCurvePrincipalDegree
import Uniruledness.AppendixA.CartierWeilComparison

/-!
# Degree on the actual Weil divisor class group of a proper integral curve
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u v w

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
variable (g : X ⟶ Spec (CommRingCat.of K)) [IsProper g]
variable (hDim : ∀ x : X, coheight x ≤ 1)

/-- Degree descends to the group of Weil divisors modulo principal divisors. -/
def curveWeilClassDegree : WeilDivisorClassGroup (X := X) →+ ℤ :=
  QuotientAddGroup.lift (principalWeilDivisor (X := X)).range
    ((AlgebraicCycle.degree g).comp (AlgebraicCycle.weilDivisors X ℤ).subtype) (by
      rintro _ ⟨a,rfl⟩
      apply AddMonoidHom.mem_ker.mpr
      exact properIntegralCurve_principal_degree_zero K g hDim (a.toMul : X.functionField))

@[simp]
theorem curveWeilClassDegree_mk (D : AlgebraicCycle.weilDivisors X ℤ) :
    curveWeilClassDegree K g hDim (QuotientAddGroup.mk' (principalWeilDivisor (X := X)).range D) =
      AlgebraicCycle.degree g D.val := rfl

/-- Degree of the class represented by a finite cover of rational
Cartier equations is the actual degree of the orders cycle. -/
@[simp]
theorem curveWeilClassDegree_cartier {I : Type v} [Finite I] (D : RationalCartierEquations X I) :
    curveWeilClassDegree K g hDim D.toWeilClass = AlgebraicCycle.degree g D.toCycle := rfl

/-- Effective Cartier representatives have nonnegative class degree. -/
theorem curveWeilClassDegree_cartier_nonneg {I : Type v} [Finite I]
    (D : RationalCartierEquations X I) (hD : D.IsEffective) :
    0 ≤ curveWeilClassDegree K g hDim D.toWeilClass := by
  rw [curveWeilClassDegree_cartier]
  exact D.degree_nonneg g hD

include hDim in
/-- The geometric degree of a Cartier divisor depends only on its class. -/
theorem curveCartier_degree_eq_of_class_eq {I : Type v} {J : Type w} [Finite I] [Finite J]
    (D : RationalCartierEquations X I) (E : RationalCartierEquations X J)
    (h : D.toWeilClass = E.toWeilClass) :
    AlgebraicCycle.degree g D.toCycle = AlgebraicCycle.degree g E.toCycle := by
  rw [← curveWeilClassDegree_cartier K g hDim D, ← curveWeilClassDegree_cartier K g hDim E, h]

end

end Uniruledness.AbelianCover
