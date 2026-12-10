import Uniruledness.AbelianCover.BranchPolynomialResidueCriterion
/-!
# Residue exactness on the explicit maximal polynomial branch charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance branchPolynomialLogBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private abbrev P := MvPolynomial (Fin 3) K

private def branchPolynomialLogEquations (i : MaximalChart) (B : Finset (Fin 4)) : B → P K :=
  fun b => hBranchPolynomialSection K i b.val

private theorem branchPolynomialLogEquations_ne_zero (i : MaximalChart) (B : Finset (Fin 4)) (b : B) :
    branchPolynomialLogEquations K i B b ≠ 0 :=
  (hBranchPolynomialSection_squarefree K i b.val).ne_zero

/-- The logarithmic coefficients define residues modulo the actual polynomial equations. -/
theorem hBranchPolynomialLogCoefficientCriterion (i : MaximalChart) (B : Finset (Fin 4)) :
    EquationLogCoefficientCriterion K (P K) (FractionRing (P K)) (branchPolynomialLogEquations K i B) :=
  branchPolynomialCriterion K i B

/-- The logarithmic affine residue map for a family of the explicit branches. -/
def hBranchPolynomialLogResidue (i : MaximalChart) (B : Finset (Fin 4)) :
    let A := P K
    let s := branchPolynomialLogEquations K i B
    equationLogCotangent K A (FractionRing A) s →ₗ[A] (∀ b, A ⧸ Ideal.span {s b}) :=
  equationLogCotangentResidue K _ _ _ (hBranchPolynomialLogCoefficientCriterion K i B)

theorem hBranchPolynomialLogResidue_surjective (i : MaximalChart) (B : Finset (Fin 4)) :
    Function.Surjective (hBranchPolynomialLogResidue K i B) :=
  equationLogCotangentResidue_surjective K _ _ _ (hBranchPolynomialLogCoefficientCriterion K i B)

theorem hBranchPolynomialLogResidue_exact (i : MaximalChart) (B : Finset (Fin 4)) :
    Function.Exact (equationLogCotangentRegular K _ _ (branchPolynomialLogEquations K i B))
      (hBranchPolynomialLogResidue K i B) :=
  equationLogCotangentResidue_exact K _ _ _ (hBranchPolynomialLogCoefficientCriterion K i B)
    (branchPolynomialLogEquations_ne_zero K i B)

end

end Uniruledness.AbelianCover
