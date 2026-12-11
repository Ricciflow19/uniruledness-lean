import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Uniruledness.AppendixA.ComplexPolynomialDerivative

/-!
# Analytic coordinates from an invertible algebraic Jacobian
-/

namespace Uniruledness.AppendixA

open scoped BigOperators

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private abbrev V := I → ℂ
private abbrev A := MvPolynomial I ℂ

/-- The matrix of evaluated algebraic partial derivatives. -/
def complexPolynomialJacobian (p : I → A (I := I)) (z : V (I := I)) : Matrix I I ℂ :=
  fun i j => MvPolynomial.aeval z (MvPolynomial.pderiv j (p i))

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual complex derivative of a polynomial map has exactly the
algebraic Jacobian determinant. -/
theorem complexPolynomialMapDifferential_det (p : I → A (I := I)) (z : V (I := I)) :
    (complexPolynomialMapDifferential p z).det = (complexPolynomialJacobian p z).det := by
  let d := complexPolynomialMapDifferential p z
  change (d : V (I := I) →ₗ[ℂ] V (I := I)).det = _
  rw [← LinearMap.det_toMatrix']
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change complexPolynomialDifferential (p i) z (Pi.single j 1) = _
  rw [complexPolynomialDifferential_apply, Finset.sum_eq_single j]
  · simp [complexPolynomialJacobian]

/-- Evaluation of a complex polynomial is holomorphic in its coordinates. -/
theorem complexPolynomial_analyticAt (p : A (I := I)) (z : V (I := I)) :
    AnalyticAt ℂ (fun v : V (I := I) => MvPolynomial.aeval v p) z := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.aeval_C, Algebra.algebraMap_self_apply] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : V (I := I) => a) z)
  | add p q hp hq =>
    have h : (fun v : V (I := I) => MvPolynomial.aeval v (p + q)) =
        (fun v : V (I := I) => MvPolynomial.aeval v p) + (fun v : V (I := I) => MvPolynomial.aeval v q) := by
      funext v
      exact map_add (MvPolynomial.aeval v) p q
    rw [h]
    exact hp.add hq
  | mul_X p j hp =>
    let L : V (I := I) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have h : (fun v : V (I := I) => MvPolynomial.aeval v (p * MvPolynomial.X j)) =
        (fun v : V (I := I) => MvPolynomial.aeval v p) * (L : V (I := I) → ℂ) := by
      funext v
      simp [L, map_mul, MvPolynomial.aeval_X]
    rw [h]
    exact hp.mul (L.analyticAt z)

theorem complexPolynomialMap_hasStrictFDerivAt (p : I → A (I := I)) (z : V (I := I)) :
    HasStrictFDerivAt (fun a i => MvPolynomial.aeval a (p i)) (complexPolynomialMapDifferential p z) z := by
  change HasStrictFDerivAt (fun a i => MvPolynomial.aeval a (p i))
    (ContinuousLinearMap.pi fun i => complexPolynomialDifferential (p i) z) z
  rw [hasStrictFDerivAt_pi]
  intro i
  exact complexPolynomial_hasStrictFDerivAt (p i) z
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, mul_zero]
  · simp

set_option maxHeartbeats 5900000 in
set_option backward.isDefEq.respectTransparency false in
/-- At a point where its evaluated algebraic Jacobian is nonzero, a
complex polynomial map gives an actual open local coordinate chart. -/
theorem complexPolynomialMap_has_localCoordinates (p : I → A (I := I)) (z : V (I := I))
    (hJac : (complexPolynomialJacobian p z).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph (V (I := I)) (V (I := I)), z ∈ e.source ∧
      (e : V (I := I) → V (I := I)) = fun a i => MvPolynomial.aeval a (p i) := by
  let f (a : V (I := I)) (i : I) := MvPolynomial.aeval a (p i)
  let d := complexPolynomialMapDifferential p z
  have hd : d.det ≠ 0 := by simpa only [d, complexPolynomialMapDifferential_det] using hJac
  let D := d.toContinuousLinearEquivOfDetNeZero hd
  have hf : HasStrictFDerivAt f d z := complexPolynomialMap_hasStrictFDerivAt p z
  have hF : HasStrictFDerivAt f (D : V (I := I) →L[ℂ] V (I := I)) z := by
    rwa [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
  exact ⟨hF.toOpenPartialHomeomorph f, hF.mem_toOpenPartialHomeomorph_source, hF.toOpenPartialHomeomorph_coe⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A polynomial coordinate map with nonsingular Jacobian has a
holomorphic local inverse at the given point. -/
theorem complexPolynomialMap_has_analyticLocalInverse (p : I → A (I := I)) (z : V (I := I))
    (hJac : (complexPolynomialJacobian p z).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph (V (I := I)) (V (I := I)), z ∈ e.source ∧
      (e : V (I := I) → V (I := I)) = (fun a i => MvPolynomial.aeval a (p i)) ∧
      AnalyticAt ℂ e.symm (e z) := by
  obtain ⟨e, hz, he⟩ := complexPolynomialMap_has_localCoordinates p z hJac
  let d := complexPolynomialMapDifferential p z
  have hd : d.det ≠ 0 := by simpa only [d, complexPolynomialMapDifferential_det] using hJac
  let D := d.toContinuousLinearEquivOfDetNeZero hd
  have hA : AnalyticAt ℂ e z := by
    rw [he]
    exact AnalyticAt.pi (fun i => complexPolynomial_analyticAt (p i) z)
  have hD : fderiv ℂ e z = D := by
    rw [he, (complexPolynomialMap_hasStrictFDerivAt p z).hasFDerivAt.fderiv]
    change d = ((d.toContinuousLinearEquivOfDetNeZero hd) : V (I := I) →L[ℂ] V (I := I))
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
  exact ⟨e, hz, he, e.analyticAt_symm' hz hA hD⟩

end

end Uniruledness.AppendixA
