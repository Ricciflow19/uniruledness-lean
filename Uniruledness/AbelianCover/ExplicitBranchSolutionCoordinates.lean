import Uniruledness.AbelianCover.ExplicitBranchAnalyticCoordinates
import Uniruledness.AbelianCover.ExplicitBranchComplexEvaluations

/-!
# Local complex coordinates at points of the affine normalization model
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Filter Uniruledness.AppendixA
open scoped Topology

noncomputable section

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

local instance branchSolutionIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ

local instance branchSolutionCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev A := MvPolynomial (Fin 3) ℂ
private abbrev V := Fin 3 → ℂ

/-- Evaluation of a polynomial in complex three-space is analytic
at every point. -/
theorem complexPolynomialEvaluation_analyticAt (p : A) (z : V) :
    AnalyticAt ℂ (fun v : V => MvPolynomial.aeval v p) z := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.aeval_C, Algebra.algebraMap_self_apply] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : V => a) z)
  | add p q hp hq =>
    have h : (fun v : V => MvPolynomial.aeval v (p + q)) =
        (fun v : V => MvPolynomial.aeval v p) + (fun v : V => MvPolynomial.aeval v q) := by
      funext v
      exact map_add (MvPolynomial.aeval v) p q
    rw [h]
    exact hp.add hq
  | mul_X p j hp =>
    let L : V →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have h : (fun v : V => MvPolynomial.aeval v (p * MvPolynomial.X j)) =
        (fun v : V => MvPolynomial.aeval v p) * (L : V → ℂ) := by
      funext v
      simp [L, map_mul, MvPolynomial.aeval_X]
    rw [h]
    exact hp.mul (L.analyticAt z)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Around the complex coordinates of an evaluation on a transverse
normalization chart, the cubic solution set has mutually inverse
local coordinates in complex dimension three. -/
theorem ExplicitBranchTransverseChart.complexCharacterEvaluation_has_localCoordinates
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i) :
    letI := C.ground
    ∀ g : BranchAlgebra C.branchSections →ₐ[ℂ] ℂ,
      let t := C.complexCharacterEvaluationsEquiv g
      let p : V × V := (C.complexPolynomialCoordinates t.val.1, t.val.2)
      let d (z : V) := MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm 3))
      let s (j : Fin 3) (z : V) := MvPolynomial.aeval z
        (hBranchPolynomialSection ℂ i (C.perm j.castSucc))
      ∃ (q : V) (decode : V → V × V) (encode : V × V → V),
        decode q = p ∧ encode p = q ∧ ContinuousAt decode q ∧ ContinuousAt encode p ∧
        (∀ᶠ v in 𝓝 q, cubicChartSolution d s (decode v) ∧ encode (decode v) = v) ∧
        ∀ᶠ v in 𝓝 p, cubicChartSolution d s v → decode (encode v) = v := by
  letI := C.ground
  intro g
  let t := C.complexCharacterEvaluationsEquiv g
  let a := C.complexPolynomialCoordinates t.val.1
  let u := t.val.2
  let d (z : V) := MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm 3))
  let s (j : Fin 3) (z : V) := MvPolynomial.aeval z
    (hBranchPolynomialSection ℂ i (C.perm j.castSucc))
  obtain ⟨B, r, e, hB, hR, hSource, hE⟩ :=
    hBranchPolynomialSections_has_analyticCoordinates_for_permutation i a C.perm
  have he (j : Fin 3) (hj : j ∈ B) (v : V) : e v j = s j v := by
    rw [congrFun (congrFun hE v) j, hR j hj]
  have hSol : cubicChartSolution d s (a, u) := C.complexCharacterEvaluation_is_solution g
  have hOff (j : Fin 3) (hj : j ∉ B) : u j ≠ 0 := by
    intro h
    apply hj
    apply (hB j).mpr
    have hp := (eq_div_iff hSol.1).mp (hSol.2 j)
    change u j ^ 3 * d a = s j a at hp
    rw [h] at hp
    change s j a = 0
    simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul] using hp.symm
  exact cubicChartSolution_has_localCoordinates d s B e a u hSource
    (complexPolynomialEvaluation_analyticAt _ a) (fun _ => complexPolynomialEvaluation_analyticAt _ a)
    he hSol hOff

end

end Uniruledness.AbelianCover
