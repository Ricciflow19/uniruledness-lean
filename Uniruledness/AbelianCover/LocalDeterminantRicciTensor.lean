import Uniruledness.AbelianCover.HermitianDeterminantCurvature

/-!
# The symmetric tensor associated with the determinant curvature
-/

namespace Uniruledness.AbelianCover

open scoped ContDiff BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- The symmetric real tensor associated with the two-form
`-ddᶜf / 2`, written using the real Hessian. -/
def localDeterminantRicciTensor (f : E → ℝ) (x v w : E) : ℝ :=
  -(fderiv ℝ (fderiv ℝ f) x v w +
    fderiv ℝ (fderiv ℝ f) x (Complex.I • v) (Complex.I • w)) / 2

private theorem complexStructure_twice (u : E) : Complex.I • (Complex.I • u) = -u := by
  rw [← mul_smul, Complex.I_mul_I, neg_one_smul]

/-- Evaluating the determinant Ricci form on a vector and the
complex partner of another gives the real Ricci tensor coefficient. -/
theorem localDeterminantRicciTensor_eq_curvature {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    localDeterminantRicciTensor f x v w =
      -(extDeriv (complexPotentialOneForm f) x ![v, Complex.I • w]) / 2 := by
  rw [localDeterminantRicciTensor, extDeriv_complexPotentialOneForm_apply hf,
    complexStructure_twice, map_neg, sub_neg_eq_add]
  rw [(hf.isSymmSndFDerivAt (by norm_num)).eq (Complex.I • w) (Complex.I • v), add_comm]

theorem localDeterminantRicciTensor_symmetric {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    localDeterminantRicciTensor f x v w = localDeterminantRicciTensor f x w v := by
  have h := hf.isSymmSndFDerivAt (by norm_num)
  simp only [localDeterminantRicciTensor]
  rw [h.eq v w, h.eq (Complex.I • v) (Complex.I • w)]

/-- The tensor is invariant under simultaneous application of the
complex structure to both arguments. -/
theorem localDeterminantRicciTensor_complexStructure (f : E → ℝ) (x v w : E) :
    localDeterminantRicciTensor f x (Complex.I • v) (Complex.I • w) =
      localDeterminantRicciTensor f x v w := by
  simp only [localDeterminantRicciTensor, complexStructure_twice, map_neg,
    ContinuousLinearMap.neg_apply, neg_neg]
  rw [add_comm]

/-- At a unitary frame, the complex trace of the determinant Ricci
tensor is minus one half the real coordinate trace of the Hessian of
the logarithmic determinant density. -/
theorem localDeterminantRicciTensor_trace {I : Type*} [Fintype I] (e : I → E)
    (f : E → ℝ) (x : E) :
    (∑ i, localDeterminantRicciTensor f x (e i) (e i)) =
      -(∑ i, (fderiv ℝ (fderiv ℝ f) x (e i) (e i) +
        fderiv ℝ (fderiv ℝ f) x (Complex.I • e i) (Complex.I • e i))) / 2 := by
  simp only [localDeterminantRicciTensor, ← Finset.sum_div, ← Finset.sum_neg_distrib]

end

end Uniruledness.AbelianCover
