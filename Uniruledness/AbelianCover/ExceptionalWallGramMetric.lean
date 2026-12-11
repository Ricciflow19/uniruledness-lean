import Uniruledness.AbelianCover.ExceptionalWallOrthogonalTransition
import Uniruledness.AbelianCover.ExceptionalWallDiskBoundary
import Uniruledness.AbelianCover.OrthogonalGramNormalization

/-!
# Orthonormalizing the wall framings for an arbitrary metric
-/

namespace Uniruledness.AbelianCover

open Matrix

noncomputable section

private abbrev J := Fin 3 × Fin 2
private abbrev D := Metric.closedBall (0 : ℂ) 1
private abbrev S := Metric.sphere (0 : ℂ) 1

/-- A continuous metric written in the two fixed tangent framings.
The Gram matrices describe the same inner product across the equator. -/
structure ExceptionalWallGramMetric where
  gram : Fin 2 → C(D, Matrix J J ℝ)
  positive : ∀ e z, (gram e z).PosDef
  boundary : ∀ z : S, gram 0 (exceptionalWallLeftBoundary z) =
    (exceptionalWallEquatorMatrix z)ᴴ * gram 1 (exceptionalWallRightBoundary z) *
      exceptionalWallEquatorMatrix z

/-- The positive inverse square root in either of the two fixed
tangent framings. -/
def ExceptionalWallGramMetric.correction (g : ExceptionalWallGramMetric) (e : Fin 2) :
    C(D, Matrix J J ℝ) :=
  ⟨fun z => gramNormalization (g.gram e z),
    gramNormalization_continuousOn.comp_continuous (g.gram e).continuous (g.positive e)⟩

theorem ExceptionalWallGramMetric.correction_orthonormal (g : ExceptionalWallGramMetric)
    (e : Fin 2) (z : D) :
    (g.correction e z)ᴴ * g.gram e z * g.correction e z = 1 :=
  gramNormalization_orthonormal _ (g.positive e z)

theorem ExceptionalWallGramMetric.correction_apply (g : ExceptionalWallGramMetric)
    (e : Fin 2) (z : D) : g.correction e z = gramNormalization (g.gram e z) := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem ExceptionalWallGramMetric.correction_det_pos (g : ExceptionalWallGramMetric)
    (e : Fin 2) (z : D) : 0 < (g.correction e z).det := by
  rw [g.correction_apply]
  exact @gramNormalization_det_pos J (inferInstance : Fintype J)
    (inferInstance : DecidableEq J) (g.gram e z) (g.positive e z)

/-- The two corrections leave the equatorial transition unchanged. -/
theorem ExceptionalWallGramMetric.correction_boundary (g : ExceptionalWallGramMetric)
    (z : S) :
    exceptionalWallEquatorMatrix z * g.correction 0 (exceptionalWallLeftBoundary z) =
      g.correction 1 (exceptionalWallRightBoundary z) * exceptionalWallEquatorMatrix z := by
  let U := exceptionalWallEquatorMatrix z
  let G := g.gram 1 (exceptionalWallRightBoundary z)
  have hG : G.PosDef := g.positive 1 (exceptionalWallRightBoundary z)
  have hU : U * Uᴴ = 1 := exceptionalWallEquatorMatrix_orthogonal z
  change U * gramNormalization (g.gram 0 (exceptionalWallLeftBoundary z)) = gramNormalization G * U
  rw [g.boundary z]
  simpa only [Matrix.one_mul] using gramNormalizedFrame_change (1 : Matrix J J ℝ) G U hG hU

end

end Uniruledness.AbelianCover
