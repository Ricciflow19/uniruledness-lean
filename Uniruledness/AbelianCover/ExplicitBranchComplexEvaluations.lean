import Uniruledness.AbelianCover.AnalyticMixedCubicCoordinates
import Uniruledness.AbelianCover.BranchAlgebraGround
import Uniruledness.AbelianCover.CubicChartComplexEvaluations
import Uniruledness.AbelianCover.ExplicitComplexKummerCover
import Uniruledness.AbelianCover.ExplicitNormalizationLocalProjective

/-!
# Complex evaluations on the actual affine normalization charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

local instance evaluationToricIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ

local instance evaluationToricCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev A := MvPolynomial (Fin 3) ℂ
private abbrev V := Fin 3 → ℂ

variable {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i)

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of the original polynomial chart to the
selected transverse affine open is a complex algebra map. -/
def ExplicitBranchTransverseChart.complexPolynomialRestriction :
    letI := C.ground
    A →ₐ[ℂ] C.ring := by
  letI := C.ground
  refine ⟨C.polyRestriction.hom, ?_⟩
  intro c
  have h := congrArg (fun f => f ≫ toricStructureMap ℂ) C.polyRestriction_comp
  rw [Category.assoc, hBranchPolynomialChart_comp, C.overGround, ← Spec.map_comp] at h
  exact ConcreteCategory.congr_hom (Spec.map_injective h) c

/-- The base coordinates of an evaluation are the values of the
original three polynomial variables. -/
def ExplicitBranchTransverseChart.complexPolynomialCoordinates :
    letI := C.ground
    (C.ring →ₐ[ℂ] ℂ) → V := by
  letI := C.ground
  exact fun g j => g (C.complexPolynomialRestriction (MvPolynomial.X j))

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a complex evaluation to the polynomial ring gives
evaluation at its original coordinates. -/
theorem ExplicitBranchTransverseChart.eval_polynomialRestriction :
    letI := C.ground
    ∀ g : C.ring →ₐ[ℂ] ℂ, g.comp C.complexPolynomialRestriction =
      MvPolynomial.aeval (C.complexPolynomialCoordinates g) := by
  letI := C.ground
  intro g
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the localized branch sections is ordinary
evaluation of the original four branch polynomials. -/
theorem ExplicitBranchTransverseChart.eval_branchSections :
    letI := C.ground
    ∀ (g : C.ring →ₐ[ℂ] ℂ) (j : Fin 4),
      g (C.branchSections j) =
        MvPolynomial.aeval (C.complexPolynomialCoordinates g) (hBranchPolynomialSection ℂ i j) := by
  letI := C.ground
  intro g j
  rw [C.branchSections_eq]
  exact DFunLike.congr_fun (C.eval_polynomialRestriction g) (hBranchPolynomialSection ℂ i j)

private abbrev ratios : Fin 3 → C.ring :=
  branchLocalRatio (C.branchSections ∘ C.perm) C.denominator

set_option backward.isDefEq.respectTransparency false in
/-- The cubic ratios on the transverse chart evaluate to the
corresponding ratios of the original branch polynomials. -/
theorem ExplicitBranchTransverseChart.eval_branchLocalRatio :
    letI := C.ground
    ∀ (h : C.ring →ₐ[ℂ] ℂ) (j : Fin 3),
      h (ratios C j) = MvPolynomial.aeval (C.complexPolynomialCoordinates h)
        (hBranchPolynomialSection ℂ i (C.perm j.castSucc)) /
        MvPolynomial.aeval (C.complexPolynomialCoordinates h)
          (hBranchPolynomialSection ℂ i (C.perm 3)) := by
  letI := C.ground
  intro h j
  have hd : h (C.denominator : C.ring) =
      MvPolynomial.aeval (C.complexPolynomialCoordinates h) (hBranchPolynomialSection ℂ i (C.perm 3)) :=
    (congrArg h C.denominator_eq).symm.trans (C.eval_branchSections h (C.perm 3))
  have hNZ : h (C.denominator : C.ring) ≠ 0 :=
    isUnit_iff_ne_zero.mp (C.denominator.isUnit.map h)
  have hInv : h (↑C.denominator⁻¹ : C.ring) = (h (C.denominator : C.ring))⁻¹ := by
    calc
      _ = 1 / h (C.denominator : C.ring) := (eq_div_iff hNZ).mpr (by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
      _ = _ := one_div _
  change h (↑C.denominator⁻¹ * C.branchSections (C.perm j.castSucc)) = _
  rw [map_mul, hInv, hd, C.eval_branchSections h (C.perm j.castSucc), div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 7200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Complex evaluations of the actual character algebra are
equivalent to complex evaluations of the associated cubic chart. -/
def ExplicitBranchTransverseChart.complexCharacterEvaluationsEquiv :
    letI := C.ground
    (BranchAlgebra C.branchSections →ₐ[ℂ] ℂ) ≃ cubicChartComplexEvaluations (ratios C) := by
  letI := C.ground
  let e := (branchMixedModelEquiv C.branchSections C.perm C.denominator C.denominator_eq).restrictScalars ℂ
  exact (show (BranchAlgebra C.branchSections →ₐ[ℂ] ℂ) ≃
      (CubicRootAlgebra (ratios C) →ₐ[ℂ] ℂ) from
    { toFun := fun g => g.comp e.symm.toAlgHom
      invFun := fun g => g.comp e.toAlgHom
      left_inv := fun g => AlgHom.ext fun a => congrArg g (e.symm_apply_apply a)
      right_inv := fun g => AlgHom.ext fun a => congrArg g (e.apply_symm_apply a) }).trans
        (cubicChartComplexEvaluationsEquiv (ratios C))

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual affine chart evaluation gives a solution of the three
polynomial cubic equations with the original base coordinates. -/
theorem ExplicitBranchTransverseChart.complexCharacterEvaluation_is_solution :
    letI := C.ground
    ∀ g : BranchAlgebra C.branchSections →ₐ[ℂ] ℂ,
      let q := C.complexCharacterEvaluationsEquiv g
      let d (z : V) := MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm 3))
      let s (j : Fin 3) (z : V) := MvPolynomial.aeval z
        (hBranchPolynomialSection ℂ i (C.perm j.castSucc))
      cubicChartSolution d s (C.complexPolynomialCoordinates q.val.1, q.val.2) := by
  letI := C.ground
  intro g
  let q := C.complexCharacterEvaluationsEquiv g
  let h := q.val.1
  let a := C.complexPolynomialCoordinates h
  let d : V → ℂ := fun z => MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm 3))
  have hd : h (C.denominator : C.ring) = d a :=
    (congrArg h C.denominator_eq).symm.trans (C.eval_branchSections h (C.perm 3))
  have hNZ : h (C.denominator : C.ring) ≠ 0 :=
    isUnit_iff_ne_zero.mp (C.denominator.isUnit.map h)
  have hDenNZ : d a ≠ 0 := by rwa [← hd]
  exact ⟨hDenNZ, fun j => (q.property j).trans (C.eval_branchLocalRatio h j)⟩

end

end Uniruledness.AbelianCover
