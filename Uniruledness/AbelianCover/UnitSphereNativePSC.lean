import Uniruledness.AbelianCover.UnitSpherePositiveScalarCurvature
import Uniruledness.AbelianCover.LinearModelRiemannianMetric
import Uniruledness.AbelianCover.CoordinateGeodesicStraightening


/-! A round sphere with the same real coordinate model as a surgery chain. -/

namespace Uniruledness.AbelianCover

open Bundle Matrix Metric
open scoped ContDiff Manifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

/-- In the real-coordinate atlas, the native unit sphere is a compact
source of positive scalar curvature for a surgery presentation. -/
theorem unitSphere_exists_nativePSC (hn : 1 < n) :
    let S := sphere (0 : E) 1
    let e := unitSphereRoundCoordinateBasis n
    letI := realLinearChartedSpace (M := S) e.symm
    letI := realLinearChartedSpace_isManifold (M := S) (n := ∞) e.symm
    ∃ G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ)
        (TangentSpace (M := S) 𝓘(ℝ, Fin n → ℝ)), ∀ p : S,
      positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G p) (chartAt (Fin n → ℝ) p p) := by
  let S := sphere (0 : E) 1
  let e := unitSphereRoundCoordinateBasis n
  let g := unitSphereRoundRiemannianMetric (F := E) (n := n)
  have h (p : S) (x : Fin n → ℝ) :
      positiveSmoothCoordinateMetricAt (riemannianMetricCoordinateMatrix g p e) x := by
    have hEq : riemannianMetricCoordinateMatrix g p e = conformalCoordinateMetric roundStereographicScale :=
      funext (unitSphereRoundRiemannianMetric_coordinateMatrix p)
    rw [hEq]
    exact ⟨Matrix.PosDef.one.smul (roundStereographicScale_pos x), roundStereographicMetric_smoothAt x,
      roundStereographicScalarCurvature_pos x (by simpa only [Fintype.card_fin] using hn)⟩
  dsimp only
  obtain ⟨G, hG, _⟩ := exists_linearModel_positiveRiemannianMetric g e (fun p q _ => h p (e.symm (chartAt _ p q)))
  exact ⟨G, hG⟩

end

end Uniruledness.AbelianCover
