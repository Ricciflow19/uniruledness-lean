import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Uniruledness.AbelianCover.BranchPolynomialResidueRegularity
import Uniruledness.AbelianCover.EquationLogCotangentResidues
import Uniruledness.AbelianCover.LogCotangentCoefficientDivisibility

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

set_option backward.isDefEq.respectTransparency false in
private theorem polynomialCotangentToFraction_injective :
    Function.Injective
      (KaehlerDifferential.map K K (P K) (FractionRing (P K))) := by
  let A := P K
  let F := FractionRing A
  let f := KaehlerDifferential.map K K A F
  intro x y h
  obtain ⟨d, hd⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors A) f).mp h
  have hd₀ : (d : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.property
  let b := mvPolynomialBasis K (Fin 3)
  apply b.repr.injective
  apply Finsupp.ext
  intro j
  apply mul_left_cancel₀ hd₀
  have hj := congrArg (fun z : Ω[A⁄K] => b.repr z j) hd
  simpa only [Submonoid.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul] using hj

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The logarithmic coefficients define residues modulo the actual
polynomial equations, for any choice of branch components. -/
theorem hBranchPolynomialLogCoefficientCriterion (i : MaximalChart) (B : Finset (Fin 4)) :
    EquationLogCoefficientCriterion K (P K) (FractionRing (P K)) (branchPolynomialLogEquations K i B) := by
  let A := P K
  let s := branchPolynomialLogEquations K i B
  intro x c h
  refine equationDLogRelation_coefficient_dvd K A (FractionRing A) (mvPolynomialBasis K (Fin 3)) s
    (branchPolynomialLogEquations_ne_zero K i B) ?_ ?_ (polynomialCotangentToFraction_injective K) x c h
  · intro b c hbc
    exact hBranchPolynomialSections_isRelPrime K i (fun h => hbc (Subtype.ext h))
  · intro b
    simpa only [s, branchPolynomialLogEquations, mvPolynomialBasis_repr_apply] using
      hBranchPolynomialSection_gradientIdeal_top K i b.val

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
