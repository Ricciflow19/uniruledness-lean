import Uniruledness.AbelianCover.ComplexAffineOpenRegularEvaluation
import Uniruledness.AbelianCover.CubicChartHolomorphicEvaluation
import Uniruledness.AbelianCover.ExplicitBranchComplexAnalyticCharts

/-!
# Regular functions in the analytic coordinates of the normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Uniruledness.AppendixA
open scoped Topology

noncomputable section

local instance regularEvaluationToricIntegral : IsIntegral (toricScheme ℂ) :=
  toricScheme_isIntegral ℂ

local instance regularEvaluationToricCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

private abbrev V := Fin 3 → ℂ

variable {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A regular function on a transverse affine chart evaluates
holomorphically in every analytic parametrization of its complex solutions. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolutionEvaluation_analyticAt :
    letI := C.ground
    ∀ (p : V → C.complexPolynomialSolutions) (x : V),
      AnalyticAt ℂ (fun y => (p y).val) x →
      ∀ u : BranchAlgebra C.branchSections,
        AnalyticAt ℂ (fun y => C.complexPolynomialSolutionsEquiv.symm (p y) u) x := by
  letI := C.ground
  intro p x hp u
  let b := branchLocalRatio (C.branchSections ∘ C.perm) C.denominator
  let a : BranchAlgebra C.branchSections ≃ₐ[C.ring] CubicRootAlgebra b :=
    branchMixedModelEquiv C.branchSections C.perm C.denominator C.denominator_eq
  let f (y : V) : BranchAlgebra C.branchSections →ₐ[ℂ] ℂ :=
    C.complexPolynomialSolutionsEquiv.symm (p y)
  let g (y : V) : CubicRootAlgebra b →ₐ[ℂ] ℂ :=
    (f y).comp (a.symm.restrictScalars ℂ).toAlgHom
  let q (y : V) := cubicChartComplexEvaluationsEquiv b (g y)
  have hCoordinates (y : V) : (C.complexPolynomialCoordinates (q y).val.1, (q y).val.2) = (p y).val := by
    have h := congrArg Subtype.val (C.complexPolynomialSolutionsEquiv.apply_symm_apply (p y))
    exact h
  have hBase (r : C.ring) :
      AnalyticAt ℂ (fun y => g y (algebraMap C.ring (CubicRootAlgebra b) r)) x := by
    let ξ (y : V) : V := (p y).val.1
    let R := MvPolynomial (Fin 3) ℂ
    let j : R →+* C.ring := C.polyRestriction.hom
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom j)) :=
      C.complexPolynomialRestriction_isOpenImmersion
    have hRestriction (y : V) : (q y).val.1.toRingHom.comp j = (MvPolynomial.aeval (ξ y)).toRingHom := by
      have h := congrArg AlgHom.toRingHom (C.eval_polynomialRestriction (q y).val.1)
      have hBaseCoordinates : C.complexPolynomialCoordinates (q y).val.1 = ξ y :=
        congrArg Prod.fst (hCoordinates y)
      rw [hBaseCoordinates] at h
      exact h
    obtain ⟨F, hF, hEq⟩ := complexAffineOpen_evaluation_has_analyticGerm C.ring j
      (q x).val.1.toRingHom (ξ x) (hRestriction x) r
    have hξ : AnalyticAt ℂ ξ x := analyticAt_fst.comp hp
    have hGerm : F ∘ ξ =ᶠ[𝓝 x] fun y => g y (algebraMap C.ring (CubicRootAlgebra b) r) := by
      filter_upwards [hξ.continuousAt.eventually hEq] with y hy
      exact hy (q y).val.1.toRingHom (hRestriction y)
    exact (hF.comp hξ).congr hGerm
  have hRoot (j : Fin 3) : AnalyticAt ℂ (fun y => g y (cubicRoot b j)) x := by
    have hEq : (fun y => g y (cubicRoot b j)) = fun y => (p y).val.2 j :=
      funext fun y => congrFun (congrArg Prod.snd (hCoordinates y)) j
    rw [hEq]
    have hSnd : AnalyticAt ℂ (fun y => (p y).val.2) x := analyticAt_snd.comp hp
    exact (analyticAt_pi_iff.mp hSnd) j
  have h := cubicChartEvaluation_analyticAt g x hBase hRoot (a u)
  have hEval : (fun y => g y (a u)) = fun y => f y u := by
    funext y
    change f y (a.symm (a u)) = f y u
    rw [a.symm_apply_apply]
  rw [hEval] at h
  exact h

end

end Uniruledness.AbelianCover
