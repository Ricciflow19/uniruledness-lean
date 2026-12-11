import Uniruledness.AbelianCover.ExplicitBranchComplexBaseDomain

/-!
# Explicit cubic solutions and the affine normalization evaluations
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

noncomputable section

local instance branchSolutionEquivIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ

local instance branchSolutionEquivCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

private abbrev V := Fin 3 → ℂ

variable {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i)

private def denominatorValue (z : V) : ℂ :=
  MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm 3))

private def numeratorValue (j : Fin 3) (z : V) : ℂ :=
  MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm j.castSucc))

/-- Over the actual open base domain, the polynomial cubic solutions
form the whole local model, including the branched points. -/
abbrev ExplicitBranchTransverseChart.complexPolynomialSolutions :=
  {p : V × V // p.1 ∈ C.complexBaseDomain ∧
    cubicChartSolution (denominatorValue C) (numeratorValue C) p}

private def baseEvaluation (z : C.complexBaseDomain) :
    letI := C.ground
    C.ring →ₐ[ℂ] ℂ :=
  ((C.complexBaseDomain_iff_existsUnique z.val).mp z.property).choose

private theorem baseEvaluation_coordinates (z : C.complexBaseDomain) :
    C.complexPolynomialCoordinates (baseEvaluation C z) = z.val :=
  ((C.complexBaseDomain_iff_existsUnique z.val).mp z.property).choose_spec.1

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A complex evaluation of the actual affine branch algebra is
equivalent to an explicit polynomial cubic solution over its open
base domain. -/
def ExplicitBranchTransverseChart.complexPolynomialSolutionsEquiv :
    letI := C.ground
    (BranchAlgebra C.branchSections →ₐ[ℂ] ℂ) ≃ C.complexPolynomialSolutions := by
  letI := C.ground
  let e := C.complexCharacterEvaluationsEquiv
  let r := branchLocalRatio (C.branchSections ∘ C.perm) C.denominator
  let f (g : BranchAlgebra C.branchSections →ₐ[ℂ] ℂ) : C.complexPolynomialSolutions :=
    let q := e g
    ⟨(C.complexPolynomialCoordinates q.val.1, q.val.2),
      C.complexPolynomialCoordinates_mem_complexBaseDomain q.val.1,
      C.complexCharacterEvaluation_is_solution g⟩
  let b (p : C.complexPolynomialSolutions) : C.complexBaseDomain := ⟨p.val.1, p.property.1⟩
  let G (p : C.complexPolynomialSolutions) : cubicChartComplexEvaluations r := by
    refine ⟨(baseEvaluation C (b p), p.val.2), fun j => ?_⟩
    have hRatio := C.eval_branchLocalRatio (baseEvaluation C (b p)) j
    rw [baseEvaluation_coordinates] at hRatio
    exact (p.property.2.2 j).trans hRatio.symm
  refine ⟨f, fun p => e.symm (G p), ?_, ?_⟩
  · intro g
    have h : G (f g) = e g := by
      apply Subtype.ext
      apply Prod.ext
      · let z := b (f g)
        change baseEvaluation C z = (e g).val.1
        exact (((C.complexBaseDomain_iff_existsUnique z.val).mp z.property).choose_spec.2
          (e g).val.1 rfl).symm
      · rfl
    change e.symm (G (f g)) = g
    rw [h, Equiv.symm_apply_apply]
  · intro p
    apply Subtype.ext
    change (C.complexPolynomialCoordinates ((e (e.symm (G p))).val.1), (e (e.symm (G p))).val.2) = p.val
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (baseEvaluation_coordinates C (b p)) rfl

end

end Uniruledness.AbelianCover
