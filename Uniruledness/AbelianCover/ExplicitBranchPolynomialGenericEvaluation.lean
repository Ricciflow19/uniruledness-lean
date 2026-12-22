import Uniruledness.AbelianCover.BranchGenericCotangentEvaluation
import Uniruledness.AbelianCover.ExplicitBranchPolynomialFractionField
import Uniruledness.AbelianCover.ExplicitKummerGenericEquationFrames
import Uniruledness.AbelianCover.NormalizationFieldGroundComparison

/-!
# Evaluation in the cover field on a maximal polynomial chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance polynomialEvaluationIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev A := MvPolynomial (Fin 3) K
private abbrev F := (X K).functionField
private abbrev L := KummerField (hBranchRatio K)

local instance polynomialEvaluationGroundField : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (F K)]

local instance polynomialEvaluationGroundCover : Algebra K (L K) :=
  normalizationFieldGroundAlgebra K (X K) (L K) (toricStructureMap K)

local instance (priority := 10000) polynomialEvaluationGroundSMul : SMul K (L K) :=
  (polynomialEvaluationGroundCover K).toSMul

local instance (priority := 10000) polynomialEvaluationFieldSMul : SMul (F K) (L K) :=
  (inferInstance : Algebra (F K) (L K)).toSMul

local instance polynomialEvaluationGroundTower : IsScalarTower K (F K) (L K) :=
  IsScalarTower.of_algebraMap_eq' (R := K) (S := F K) (A := L K)
    (normalizationFieldGroundHom_explicitKummer K)

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

/-- The embedding of the polynomial coefficients into the cover field. -/
abbrev hBranchPolynomialCoverFieldAlgebra (i : MaximalChart) : Algebra (A K) (L K) :=
  ((algebraMap (F K) (L K)).comp (hBranchPolynomialFieldMap K i)).toAlgebra

/-- The fixed Kummer frame read in the polynomial chart's equations. -/
def hBranchPolynomialFrameGenericEquiv (i : MaximalChart) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    letI := hBranchPolynomialFieldAlgebra K i
    BranchAlgebra (algebraMap (A K) (F K) ∘ hBranchPolynomialSection K i) ≃ₐ[F K] L K :=
  hBranchGenericFiberAtEquations K i _ (funext (hBranchPolynomialSection_functionField K i)) hζ

/-- Evaluate the branch algebra of a polynomial chart in the generic field. -/
def hBranchPolynomialFrameGenericMap (i : MaximalChart) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    BranchAlgebra (hBranchPolynomialSection K i) →ₐ[K] L K := by
  letI := hBranchPolynomialFieldAlgebra K i
  letI := hBranchPolynomialFieldScalarTower K i
  exact branchGenericAlgHom (K := K) (hBranchPolynomialSection K i) (hBranchPolynomialFrameGenericEquiv K i hζ)

theorem hBranchPolynomialFrameGenericMap_coeff (i : MaximalChart) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    (x : A K) :
    letI := hBranchPolynomialCoverFieldAlgebra K i
    hBranchPolynomialFrameGenericMap K i hζ (algebraMap (A K) (BranchAlgebra (hBranchPolynomialSection K i)) x) =
      algebraMap (A K) (L K) x := by
  letI := hBranchPolynomialFieldAlgebra K i
  letI := hBranchPolynomialFieldScalarTower K i
  exact branchGenericAlgHom_algebraMap (K := K) _ (hBranchPolynomialFrameGenericEquiv K i hζ) x

/-- Ground scalars in the polynomial ring and its cover field use the
same inclusion as the base function field. -/
theorem hBranchPolynomialCoverFieldScalarTower (i : MaximalChart) :
    letI := hBranchPolynomialFieldAlgebra K i
    letI := hBranchPolynomialCoverFieldAlgebra K i
    letI : SMul (A K) (L K) := (hBranchPolynomialCoverFieldAlgebra K i).toSMul
    IsScalarTower K (A K) (L K) := by
  letI := hBranchPolynomialFieldAlgebra K i
  letI := hBranchPolynomialCoverFieldAlgebra K i
  letI : SMul (A K) (L K) := (hBranchPolynomialCoverFieldAlgebra K i).toSMul
  letI := hBranchPolynomialFieldScalarTower K i
  refine IsScalarTower.of_algebraMap_eq (R := K) (S := A K) (A := L K) ?_
  intro k
  change algebraMap K (L K) k = algebraMap (F K) (L K) (algebraMap (A K) (F K) (algebraMap K (A K) k))
  rw [← IsScalarTower.algebraMap_apply K (A K) (F K), ← IsScalarTower.algebraMap_apply K (F K) (L K)]

end

end Uniruledness.AbelianCover
