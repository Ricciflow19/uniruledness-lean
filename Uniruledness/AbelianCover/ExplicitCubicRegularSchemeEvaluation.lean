import Uniruledness.AbelianCover.BranchMixedChartRootCoordinates
import Uniruledness.AbelianCover.ExplicitBranchComplexRegularEvaluation
import Uniruledness.AbelianCover.ExplicitCubicComplexPoint

/-!
# Compatible scheme and holomorphic evaluations of the cubic quotient
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

local instance cubicRegularEvalIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance cubicRegularEvalCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

private abbrev V := Fin 3 → ℂ

variable {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i)

private abbrev B := BranchCubicQuotient (C.branchSections ∘ C.perm)

/-- The evaluation of the cubic quotient ring associated to an ordinary
solution, transported from its character algebra. -/
def ExplicitBranchTransverseChart.complexCubicQuotientEvaluation
    (q : C.complexPolynomialSolutions) : B C →+* ℂ :=
  letI := C.ground
  (C.complexPolynomialSolutionsEquiv.symm q).toRingHom.comp
    (branchCubicQuotientRelabelEquiv C.branchSections C.perm C.denominator C.denominator_eq).toRingHom

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of every element of the cubic quotient ring is holomorphic
in the solution coordinates. -/
theorem ExplicitBranchTransverseChart.complexCubicQuotientEvaluation_analyticAt
    (q : V → C.complexPolynomialSolutions) (x : V) (hq : AnalyticAt ℂ (fun y => (q y).val) x)
    (u : B C) : AnalyticAt ℂ (fun y => C.complexCubicQuotientEvaluation (q y) u) x := by
  let a := branchCubicQuotientRelabelEquiv C.branchSections C.perm C.denominator C.denominator_eq
  exact C.complexPolynomialSolutionEvaluation_analyticAt q x hq (a u)

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original polynomial variables evaluate to the decoded base
coordinates in the regular cubic chart. -/
theorem ExplicitBranchTransverseChart.complexCubicQuotientEvaluation_polynomialCoordinate
    (q : C.complexPolynomialSolutions) (j : Fin 3) :
    letI := C.ground
    C.complexCubicQuotientEvaluation q
      (algebraMap C.ring (B C) (C.complexPolynomialRestriction (MvPolynomial.X j))) =
      q.val.1 j := by
  letI := C.ground
  let g := C.complexPolynomialSolutionsEquiv.symm q
  let k := C.complexCharacterEvaluationsEquiv g
  let r := branchLocalRatio (C.branchSections ∘ C.perm) C.denominator
  let e := branchMixedModelEquiv C.branchSections C.perm C.denominator C.denominator_eq
  let m := branchCubicQuotientRelabelEquiv C.branchSections C.perm C.denominator C.denominator_eq
  let u := C.complexPolynomialRestriction (MvPolynomial.X j)
  have hQ : (C.complexPolynomialCoordinates k.val.1, k.val.2) = q.val :=
    congrArg Subtype.val (C.complexPolynomialSolutionsEquiv.apply_symm_apply q)
  change g (m (algebraMap C.ring (B C) u)) = q.val.1 j
  rw [m.commutes]
  have h := congrFun (congrArg Prod.fst hQ) j
  change g (e.symm (algebraMap C.ring (CubicRootAlgebra r) u)) = _ at h
  rwa [e.symm.commutes] at h

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The regular quotient generators evaluate to the decoded radicals. -/
theorem ExplicitBranchTransverseChart.complexCubicQuotientEvaluation_root
    (q : C.complexPolynomialSolutions) (j : Fin 3) :
    C.complexCubicQuotientEvaluation q (branchQuotientRoot (C.branchSections ∘ C.perm) j) = q.val.2 j := by
  letI := C.ground
  let g := C.complexPolynomialSolutionsEquiv.symm q
  let k := C.complexCharacterEvaluationsEquiv g
  let r := branchLocalRatio (C.branchSections ∘ C.perm) C.denominator
  let e := branchMixedModelEquiv C.branchSections C.perm C.denominator C.denominator_eq
  let m := branchCubicQuotientRelabelEquiv C.branchSections C.perm C.denominator C.denominator_eq
  have hQ : (C.complexPolynomialCoordinates k.val.1, k.val.2) = q.val :=
    congrArg Subtype.val (C.complexPolynomialSolutionsEquiv.apply_symm_apply q)
  have h := congrFun (congrArg Prod.snd hQ) j
  change g (e.symm (cubicRoot r j)) = q.val.2 j at h
  rw [branchMixedModelEquiv_symm_root] at h
  change g (m (branchQuotientRoot (C.branchSections ∘ C.perm) j)) = q.val.2 j
  rwa [branchCubicQuotientRelabelEquiv_root]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The same evaluation gives the specified base and projective radical
coordinates as morphisms of schemes. -/
theorem ExplicitBranchTransverseChart.complexCubicQuotientEvaluation_schemeCoordinates
    (q : C.complexPolynomialSolutions) :
    letI := C.ground
    let x := Spec.map (CommRingCat.ofHom (C.complexCubicQuotientEvaluation q))
    x ≫ Spec.map (CommRingCat.ofHom (algebraMap C.ring (B C))) ≫ C.chart =
      complexAffinePoint q.val.1 ≫ hBranchPolynomialChart ℂ i ∧
    x ≫ branchCubicToProjective ℂ C.ring C.branchSections C.perm =
      complexProjectiveSchemePoint (Fin 4) (branchComplexProjectiveChart C.perm q.val.2) := by
  letI := C.ground
  let α := C.complexCubicQuotientEvaluation q
  let g := C.complexPolynomialSolutionsEquiv.symm q
  let k := C.complexCharacterEvaluationsEquiv g
  let r := branchLocalRatio (C.branchSections ∘ C.perm) C.denominator
  let e := branchMixedModelEquiv C.branchSections C.perm C.denominator C.denominator_eq
  let m := branchCubicQuotientRelabelEquiv C.branchSections C.perm C.denominator C.denominator_eq
  have hQ : (C.complexPolynomialCoordinates k.val.1, k.val.2) = q.val :=
    congrArg Subtype.val (C.complexPolynomialSolutionsEquiv.apply_symm_apply q)
  have hBase (u : C.ring) : α (algebraMap C.ring (B C) u) = k.val.1 u := by
    change g (m (algebraMap C.ring (B C) u)) = g (e.symm (algebraMap C.ring (CubicRootAlgebra r) u))
    rw [m.commutes, e.symm.commutes]
  have hRoot (j : Fin 3) : α (branchQuotientRoot (C.branchSections ∘ C.perm) j) = q.val.2 j :=
    C.complexCubicQuotientEvaluation_root q j
  change Spec.map (CommRingCat.ofHom α) ≫ Spec.map (CommRingCat.ofHom (algebraMap C.ring (B C))) ≫
    C.chart = _ ∧ Spec.map (CommRingCat.ofHom α) ≫ branchCubicToProjective ℂ C.ring C.branchSections C.perm = _
  constructor
  · have hC : α.comp (algebraMap C.ring (B C)) = k.val.1.toRingHom := RingHom.ext hBase
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hC, ← C.polyRestriction_comp,
      ← Category.assoc, C.complexBaseEvaluation_morphism]
    have h := congrArg Prod.fst hQ
    exact congrArg (fun v : V => complexAffinePoint v ≫ hBranchPolynomialChart ℂ i) h
  · have hG (u : ℂ) : α (algebraMap C.ring (B C) (algebraMap ℂ C.ring u)) = u := by
      rw [hBase, k.val.1.commutes, Algebra.algebraMap_self_apply]
    have hChart := branchCubicToProjective_complexEvaluation C.branchSections C.perm α hG
    rwa [show (fun j => α (branchQuotientRoot (C.branchSections ∘ C.perm) j)) = q.val.2 from funext hRoot] at hChart

end

end Uniruledness.AbelianCover
