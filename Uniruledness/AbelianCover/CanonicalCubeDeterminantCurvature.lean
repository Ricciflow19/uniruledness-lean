import Uniruledness.AbelianCover.AnalyticComplexPotential

/-!
# The local curvature of the canonical cube
-/

namespace Uniruledness.AbelianCover

open scoped ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- The canonical cube uses the inverse cube of the tangent
determinant density. Its curvature, in the same sign convention
for the two determinant lines, is minus three times that of the
tangent determinant. -/
theorem canonicalCubeDeterminantCurvature_eq_neg_three {m : E → ℝ} {x : E}
    (hm : ContDiffAt ℝ 2 m x) (hp : 0 < m x) :
    extDeriv (complexPotentialOneForm (fun y => Real.log (((m y)⁻¹) ^ 3))) x =
      (-3 : ℝ) • extDeriv (complexPotentialOneForm (fun y => Real.log (m y))) x := by
  have h : (fun y => Real.log (((m y)⁻¹) ^ 3)) = fun y => (-3 : ℝ) * Real.log (m y) := by
    funext y
    rw [Real.log_pow, Real.log_inv]
    push_cast
    ring
  rw [h, extDeriv_complexPotentialOneForm_const_mul (-3) (hm.log hp.ne')]

end

end Uniruledness.AbelianCover
