import Uniruledness.AbelianCover.LinearBoundaryAtlas
import Mathlib.Geometry.Manifold.Instances.Real

/-! Standard Euclidean coordinates on the boundary of a smooth
manifold with boundary. -/

namespace Uniruledness.AbelianCover

open Function Set
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def halfSpaceBoundaryInclusion (d : ℕ) : (Fin d → ℝ) →L[ℝ] Euc (d + 1) :=
  let L : (Fin d → ℝ) →ₗ[ℝ] Euc (d + 1) :=
    { toFun := fun x => WithLp.toLp 2 (Fin.cons 0 x)
      map_add' := fun x y => by
        ext i
        refine Fin.cases ?_ (fun _ => ?_) i
        · simp
        · rfl
      map_smul' := fun r x => by
        ext i
        refine Fin.cases ?_ (fun _ => ?_) i
        · simp
        · rfl }
  L.toContinuousLinearMap

private def halfSpaceBoundaryProjection (d : ℕ) : Euc (d + 1) →L[ℝ] (Fin d → ℝ) :=
  let L : Euc (d + 1) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun x i => x i.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  L.toContinuousLinearMap

/-- The frontier of the Euclidean half-space is the coordinate
hyperplane obtained by setting the first coordinate to zero. -/
def halfSpaceLinearBoundaryCoordinates (d : ℕ) :
    LinearBoundaryCoordinates (𝓡∂ (d + 1)) (Fin d → ℝ) where
  inclusion := halfSpaceBoundaryInclusion d
  project := halfSpaceBoundaryProjection d
  left_inv := fun x => by
    funext i
    rfl
  range_inclusion := by
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro hz
      refine ⟨halfSpaceBoundaryProjection d z, ?_⟩
      ext i
      refine Fin.cases ?_ (fun _ => ?_) i
      · exact hz
      · rfl

variable {W : Type*} [TopologicalSpace W] {d : ℕ}
  [ChartedSpace (EuclideanHalfSpace (d + 1)) W] [IsManifold (𝓡∂ (d + 1)) ∞ W]

/-- The boundary of a smooth manifold of dimension d + 1 carries
the smooth d-dimensional atlas induced by the boundary charts. -/
theorem halfSpaceBoundary_isManifold :
    letI := linearBoundaryChartedSpace (𝓡∂ (d + 1)) (halfSpaceLinearBoundaryCoordinates d) (M := W)
    IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ ((𝓡∂ (d + 1)).boundary W) :=
  linearBoundary_isManifold (𝓡∂ (d + 1)) (halfSpaceLinearBoundaryCoordinates d)

end

end Uniruledness.AbelianCover
