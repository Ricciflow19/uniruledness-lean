import Uniruledness.AbelianCover.NormalizationRealManifold
import Uniruledness.AbelianCover.PositiveJacobianAtlas

/-! The complex atlas gives the orientation of the paper's actual
six-dimensional real manifold. -/

namespace Uniruledness.AbelianCover

open Function Set
open scoped ContDiff Manifold

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ

/-- The actual normalization has a positively oriented real atlas. -/
theorem normalizationComplexPoints_positiveJacobianAtlas :
    letI := normalizationComplexAnalyticChartedSpace
    PositiveJacobianAtlas 𝓘(ℝ, V) Z := by
  let := normalizationComplexAnalyticChartedSpace
  apply positiveJacobianAtlas_self_iff.mpr
  rintro _ ⟨q, rfl⟩ _ ⟨r, rfl⟩ x hx
  let A := (normalizationComplexPoint_has_analyticChart q).choose
  let B := (normalizationComplexPoint_has_analyticChart r).choose
  exact A.real_transition_det_pos B x hx

end

end Uniruledness.AbelianCover
