import Uniruledness.AbelianCover.ExteriorMixedWedgeTrace
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The scalar normalization in the pointwise Kähler trace identity
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {I M : Type*} [Fintype I] [DecidableEq I] [AddCommGroup M] [Module ℝ M]

/-- In a real orthonormal basis arranged as complex planes, the two
diagonal Ricci entries in each plane agree. Thus the sum of the
diagonal Ricci-form coefficients is half the real scalar curvature. -/
theorem kahlerPlaneRicci_trace (R : Matrix (I × Fin 2) (I × Fin 2) ℝ)
    (hJ : ∀ u : I, R (u, 0) (u, 0) = R (u, 1) (u, 1)) :
    R.trace = 2 * ∑ u, R (u, 1) (u, 1) := by
  rw [Matrix.trace, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fin.sum_univ_two]
  change R (u, 0) (u, 0) + R (u, 1) (u, 1) = _
  rw [hJ u, two_mul]

/-- Express the pointwise mixed wedge in the manuscript's scalar
convention, namely half the trace of the real Ricci tensor. The input
covector pairs are ordered as an orthonormal frame and its complex
partners. -/
theorem kahlerScalar_wedge_identity [Nonempty I] {K : Type*} (t : Finset K)
    (e : I → Fin 2 → M) (R : Matrix (I × Fin 2) (I × Fin 2) ℝ)
    (hJ : ∀ u : I, R (u, 0) (u, 0) = R (u, 1) (u, 1))
    (i j : K → I) (a b : K → Fin 2) (c : K → ℝ)
    (hDifferent : ∀ k ∈ t, i k ≠ j k) :
    let pair (u : I) := exteriorCovectorPair (e u 0) (e u 1)
    let ω := ∑ u, pair u
    let ρ := (∑ u, algebraMap ℝ (ExteriorAlgebra ℝ M) (R (u, 1) (u, 1)) * pair u) +
      ∑ k ∈ t, algebraMap ℝ (ExteriorAlgebra ℝ M) (c k) *
        exteriorCovectorPair (e (i k) (a k)) (e (j k) (b k))
    Fintype.card I • (ρ * ω ^ (Fintype.card I - 1)) =
      algebraMap ℝ (ExteriorAlgebra ℝ M) (R.trace / 2) * ω ^ Fintype.card I := by
  have h := exteriorMixedWedge_relativeTrace (Finset.univ : Finset I) t e (fun _ => 1)
    (fun u => R (u, 1) (u, 1)) i j a b c Finset.univ_nonempty
    (fun _ _ => one_ne_zero) (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    hDifferent
  have hTrace : R.trace / 2 = ∑ u, R (u, 1) (u, 1) := by
    rw [kahlerPlaneRicci_trace R hJ]
    ring
  simpa only [Finset.card_univ, map_one, one_mul, div_one, hTrace] using h

end

end Uniruledness.AbelianCover
