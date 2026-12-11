import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Basic

/-!
# Evaluation of algebraic partials as the complex Fréchet derivative
-/

namespace Uniruledness.AppendixA

open scoped BigOperators

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private abbrev V := I → ℂ
private abbrev A := MvPolynomial I ℂ

/-- The analytic linear map represented by the evaluated polynomial
partials in the ordinary coordinate basis. -/
def complexPolynomialDifferential (p : A (I := I)) (z : V (I := I)) :
    V (I := I) →L[ℂ] ℂ :=
  ∑ j, MvPolynomial.aeval z (MvPolynomial.pderiv j p) • ContinuousLinearMap.proj j

theorem complexPolynomialDifferential_apply (p : A (I := I)) (z v : V (I := I)) :
    complexPolynomialDifferential p z v = ∑ j, MvPolynomial.aeval z (MvPolynomial.pderiv j p) * v j := by
  simp only [complexPolynomialDifferential, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A polynomial over the complex numbers is strictly differentiable,
with the partial derivatives computed in its coordinate ring. -/
theorem complexPolynomial_hasStrictFDerivAt (p : A (I := I)) (z : V (I := I)) :
    HasStrictFDerivAt (fun a : V (I := I) => MvPolynomial.aeval a p)
      (complexPolynomialDifferential p z) z := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : complexPolynomialDifferential (MvPolynomial.C a) z = 0 := by
      ext v
      simp [complexPolynomialDifferential_apply, MvPolynomial.pderiv_C]
    rw [h]
    simpa only [MvPolynomial.aeval_C, Algebra.algebraMap_self_apply] using
        (hasStrictFDerivAt_const (𝕜 := ℂ) a z)
  | add p q hp hq =>
    have hDifferential : complexPolynomialDifferential (p + q) z =
        complexPolynomialDifferential p z + complexPolynomialDifferential q z := by
      ext v
      simp only [complexPolynomialDifferential_apply, map_add, add_mul, Finset.sum_add_distrib,
        ContinuousLinearMap.add_apply]
    have hFun : (fun a : V (I := I) => MvPolynomial.aeval a (p + q)) =
        (fun a : V (I := I) => MvPolynomial.aeval a p) +
          (fun a : V (I := I) => MvPolynomial.aeval a q) := by
      funext a
      exact map_add (MvPolynomial.aeval a) p q
    rw [hDifferential, hFun]
    exact hp.add hq
  | mul_X p i hp =>
    let L : V (I := I) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hL : HasStrictFDerivAt (fun v : V (I := I) => v i) L z := L.hasStrictFDerivAt
    have hDifferential : complexPolynomialDifferential (p * MvPolynomial.X i) z =
        z i • complexPolynomialDifferential p z + MvPolynomial.aeval z p • L := by
      ext v
      simp only [complexPolynomialDifferential_apply, MvPolynomial.pderiv_mul, map_add, map_mul,
        MvPolynomial.aeval_X, add_mul, Finset.sum_add_distrib, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, L, ContinuousLinearMap.proj_apply]
      have hLeft : (∑ j, MvPolynomial.aeval z (MvPolynomial.pderiv j p) * z i * v j) =
          z i * ∑ j, MvPolynomial.aeval z (MvPolynomial.pderiv j p) * v j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hRight : (∑ j, MvPolynomial.aeval z p *
          MvPolynomial.aeval z (MvPolynomial.pderiv j (MvPolynomial.X i : A (I := I))) * v j) =
          MvPolynomial.aeval z p * v i := by
        rw [Finset.sum_eq_single i]
        · rw [MvPolynomial.pderiv_X_self, map_one, mul_one]
        · intro j _ hji
          rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hji), map_zero, mul_zero, zero_mul]
        · simp
      rw [hLeft, hRight]
    have hFun : (fun a : V (I := I) => MvPolynomial.aeval a (p * MvPolynomial.X i)) =
        (fun a : V (I := I) => MvPolynomial.aeval a p) * (fun a : V (I := I) => a i) := by
      funext a
      simp only [map_mul, MvPolynomial.aeval_X, Pi.mul_apply]
    rw [hDifferential, add_comm, hFun]
    exact hp.mul hL

/-- The derivative of a polynomial coordinate map has the evaluated
partials as its matrix entries, with the target-coordinate index first. -/
def complexPolynomialMapDifferential {J : Type} [Fintype J] (p : J → A (I := I)) (z : V (I := I)) :
    V (I := I) →L[ℂ] (J → ℂ) :=
  ContinuousLinearMap.pi fun j => complexPolynomialDifferential (p j) z

theorem complexPolynomialMap_hasFDerivAt {J : Type} [Fintype J] (p : J → A (I := I)) (z : V (I := I)) :
    HasFDerivAt (fun a : V (I := I) => fun j => MvPolynomial.aeval a (p j))
      (complexPolynomialMapDifferential p z) z := by
  unfold complexPolynomialMapDifferential
  rw [hasFDerivAt_pi]
  intro j
  exact (complexPolynomial_hasStrictFDerivAt (p j) z).hasFDerivAt

end

end Uniruledness.AppendixA
