import Uniruledness.AbelianCover.ParametricCoordinateScalarCurvature

/-! Uniform scalar curvature bounds along compact families of evaluation points. -/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {I X Y : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Y]

/-- Strict scalar-curvature bounds at a compact set of parameter and
point pairs persist along a continuous family of nearby pairs. -/
theorem coordinateScalarCurvature_family_eventually_gt_at_compact_points
    (g : X → (I → ℝ) → Matrix I I ℝ) (p : ℝ × Y → X × (I → ℝ))
    {K : Set Y} (hK : IsCompact K) (β : ℝ)
    (hp : ∀ y ∈ K, ContinuousAt p (0, y))
    (hg : ∀ y ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => g z.1 z.2 i j) (p (0, y)))
    (hDet : ∀ y ∈ K, IsUnit (g (p (0, y)).1 (p (0, y)).2).det)
    (hScalar : ∀ y ∈ K, β < coordinateScalarCurvature (g (p (0, y)).1)
      (coordinateChristoffel (g (p (0, y)).1)) (p (0, y)).2) :
    ∀ᶠ r in 𝓝 0, ∀ y ∈ K, IsUnit (g (p (r, y)).1 (p (r, y)).2).det ∧
      β < coordinateScalarCurvature (g (p (r, y)).1) (coordinateChristoffel (g (p (r, y)).1)) (p (r, y)).2 := by
  apply hK.eventually_forall_of_forall_eventually
  intro y hy
  have hR := coordinateScalarCurvature_family_continuousAt g (p (0, y)) (hg y hy) (hDet y hy)
  have hB : (p (0, y) |> fun z => coordinateScalarCurvature (g z.1) (coordinateChristoffel (g z.1)) z.2) ∈ Ioi β := hScalar y hy
  have hR' := (hR.comp (hp y hy)).eventually (isOpen_Ioi.eventually_mem hB)
  have hD := ((hp y hy).eventually (coordinateMatrix_eventually_nonsingular_differentiable
    (hg y hy) (hDet y hy))).mono fun _ h => h.1
  exact hD.and hR'

end

end Uniruledness.AbelianCover
