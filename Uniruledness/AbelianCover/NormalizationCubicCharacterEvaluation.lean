import Uniruledness.AbelianCover.BranchMixedChartMonomials
import Uniruledness.AbelianCover.ExplicitCubicRegularSchemeEvaluation
import Uniruledness.AbelianCover.ExplicitKummerRationalCotangentCharacters
import Uniruledness.AbelianCover.NormalizationComplexScalarCharacter
import Uniruledness.AbelianCover.TransverseProjectiveGenericSpec

/-!
# Evaluation of the regular character basis in a transverse cubic chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

local instance cubicCharacterIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance cubicCharacterCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

variable {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i)

private abbrev B := BranchCubicQuotient (C.branchSections ∘ C.perm)
private abbrev E := branchCubicQuotientRelabelEquiv C.branchSections C.perm C.denominator C.denominator_eq

/-- The local cubic coordinate expression of the regular character frame. -/
def ExplicitBranchTransverseChart.cubicCharacterBasis (a : CoverCharacter) : B C :=
  (E C).symm (branchBasis C.branchSections a 1)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem ExplicitBranchTransverseChart.genericCubicEvaluation_injective :
    Function.Injective (C.genericCubicEvaluation ℂ hBranchComplexCubeRoot_primitive) := by
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  let e := C.projectiveGenericEquiv ℂ hBranchComplexCubeRoot_primitive
  let f := affineChartFunctionFieldMap C.chart
  exact e.injective.comp ((branchAlgebraMap_injective f.hom C.branchSections
    (affineChartFunctionFieldMap_injective C.chart)).comp (E C).injective)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem ExplicitBranchTransverseChart.genericCubicEvaluation_characterBasis (a : CoverCharacter) :
    C.genericCubicEvaluation ℂ hBranchComplexCubeRoot_primitive (C.cubicCharacterBasis a) =
      hBranchGenericCharacterFunction ℂ i hBranchComplexCubeRoot_primitive a := by
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  let f := (affineChartFunctionFieldMap C.chart).hom
  change C.projectiveGenericEquiv ℂ hBranchComplexCubeRoot_primitive
    (branchAlgebraMap f C.branchSections ((E C) ((E C).symm (branchBasis C.branchSections a 1)))) = _
  rw [AlgEquiv.apply_symm_apply, branchAlgebraMap_basis, map_one]
  exact hBranchGenericFiberAtEquations_basis_one ℂ i _ _ hBranchComplexCubeRoot_primitive a

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
theorem ExplicitBranchTransverseChart.complexCubicQuotientEvaluation_characterBasis
    (q : C.complexPolynomialSolutions) (a : CoverCharacter) :
    C.complexCubicQuotientEvaluation q (C.cubicCharacterBasis a) =
      MvPolynomial.aeval q.val.1 (hBranchPolynomialSection ℂ i (C.perm 3)) ^ characterDegree a *
        ∏ j, q.val.2 j ^ (cubicBranchWeight a (C.perm j.castSucc) : ℕ) := by
  letI := C.ground
  let r := branchLocalRatio (C.branchSections ∘ C.perm) C.denominator
  let g := C.complexPolynomialSolutionsEquiv.symm q
  let M := branchMixedModelEquiv C.branchSections C.perm C.denominator C.denominator_eq
  let k := C.complexCharacterEvaluationsEquiv g
  let ev : CubicRootAlgebra r →+* ℂ := g.toRingHom.comp M.symm.toRingHom
  have hQ : (C.complexPolynomialCoordinates k.val.1, k.val.2) = q.val :=
    congrArg Subtype.val (C.complexPolynomialSolutionsEquiv.apply_symm_apply q)
  have hBase : ev (algebraMap C.ring (CubicRootAlgebra r) (C.denominator : C.ring)) =
      MvPolynomial.aeval q.val.1 (hBranchPolynomialSection ℂ i (C.perm 3)) := by
    change k.val.1 (C.denominator : C.ring) = _
    rw [← C.denominator_eq, C.eval_branchSections, show C.complexPolynomialCoordinates k.val.1 = q.val.1 from
      congrArg Prod.fst hQ]
  have hRoot (j : Fin 3) : ev (cubicRoot r j) = q.val.2 j :=
    congrFun (congrArg Prod.snd hQ) j
  change g ((E C) ((E C).symm (branchBasis C.branchSections a 1))) = _
  rw [AlgEquiv.apply_symm_apply]
  calc
    g (branchBasis C.branchSections a 1) = ev (M (branchBasis C.branchSections a 1)) :=
      (congrArg g (M.symm_apply_apply _)).symm
    _ = _ := by
      rw [branchMixedModelEquiv_basis]
      simp only [map_one, one_mul, map_mul, map_pow, map_prod]
      change ev (algebraMap C.ring (CubicRootAlgebra r) (C.denominator : C.ring)) ^ characterDegree a *
        (∏ j, ev (cubicRoot r j) ^ (branchCharacterRelabel C.perm a j).val) = _
      rw [hBase]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [hRoot]
      congr 1

end

end Uniruledness.AbelianCover
