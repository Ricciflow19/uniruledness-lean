import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Uniruledness.AbelianCover.BranchPolynomialResidueRegularity
import Uniruledness.AbelianCover.EquationLogCotangentResidues
import Uniruledness.AbelianCover.LogCotangentCoefficientDivisibility

/-!
# The residue coefficient criterion for the explicit polynomial branch charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance branchCriterionBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private abbrev P := MvPolynomial (Fin 3) K

set_option backward.isDefEq.respectTransparency false in
private theorem polynomialFractionCotangent_injective {E : Type u} [Field E]
    [Algebra K E] [Algebra (P K) E] [IsScalarTower K (P K) E] [IsFractionRing (P K) E] :
    Function.Injective (KaehlerDifferential.map K K (P K) E) := by
  let A := P K
  let f := KaehlerDifferential.map K K A E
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

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem branchPolynomialCriterion (i : MaximalChart) (U : Finset (Fin 4))
    {E : Type u} [Field E] [Algebra K E] [Algebra (P K) E] [IsScalarTower K (P K) E] [IsFractionRing (P K) E] :
    EquationLogCoefficientCriterion K (P K) E (fun b : U => hBranchPolynomialSection K i b.val) := by
  let A := P K
  let q (b : U) := hBranchPolynomialSection K i b.val
  intro x c h
  refine equationDLogRelation_coefficient_dvd K A E (mvPolynomialBasis K (Fin 3)) q
    (fun b => (hBranchPolynomialSection_squarefree K i b.val).ne_zero)
    ?_ ?_ (polynomialFractionCotangent_injective K) x c h
  · intro b c hbc
    exact hBranchPolynomialSections_isRelPrime K i (fun h => hbc (Subtype.ext h))
  · intro b
    let z := hBranchPolynomialSection K i b.val
    change Ideal.span (insert z (Set.range fun j : Fin 3 =>
      (mvPolynomialBasis K (Fin 3)).repr (D K (MvPolynomial (Fin 3) K) z) j)) = ⊤
    have hGradient : (fun j : Fin 3 => (mvPolynomialBasis K (Fin 3)).repr
        (D K (MvPolynomial (Fin 3) K) z) j) = fun j => MvPolynomial.pderiv j z := by
      funext j
      rw [mvPolynomialBasis_repr_apply]
    rw [hGradient]
    exact hBranchPolynomialSection_gradientIdeal_top K i b.val

end

end Uniruledness.AbelianCover
