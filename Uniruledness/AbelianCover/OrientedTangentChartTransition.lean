import Uniruledness.AbelianCover.PositiveJacobianAtlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! A positively oriented atlas has positive determinant on the
linear change between any two native tangent chart coordinates. -/

namespace Uniruledness.AbelianCover

open Function Set
open scoped ContDiff Manifold

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- The chart derivative that assigns coordinates in a preferred
chart to a tangent vector. -/
def tangentChartCoordinates (p x : M) : TangentSpace I x →L[ℝ] E :=
  mfderiv I 𝓘(ℝ, E) (extChartAt I p) x

/-- The derivative of the inverse chart, viewed as a basis map into
the tangent space. -/
def tangentChartLift (p x : M) : E →L[ℝ] TangentSpace I x :=
  mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) (extChartAt I p x)

theorem tangentChartCoordinates_comp_lift (p x : M) (hx : x ∈ (extChartAt I p).source) :
    (tangentChartCoordinates (I := I) p x).comp (tangentChartLift (I := I) p x) =
      ContinuousLinearMap.id ℝ E :=
  mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hx

theorem tangentChartLift_comp_coordinates (p x : M) (hx : x ∈ (extChartAt I p).source) :
    (tangentChartLift (I := I) p x).comp (tangentChartCoordinates (I := I) p x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) :=
  mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx

/-- The positive Jacobian condition is precisely positivity of the
tangent-coordinate change wherever the two preferred charts overlap. -/
theorem tangentChartTransition_det_pos (hOriented : PositiveJacobianAtlas I M)
    {p q x : M} (hp : x ∈ (extChartAt I p).source) (hq : x ∈ (extChartAt I q).source) :
    0 < ((tangentChartCoordinates (I := I) q x).comp (tangentChartLift (I := I) p x)).toLinearMap.det := by
  let d := chartAt H p
  let c := chartAt H q
  let z := extChartAt I p x
  have hxD : x ∈ d.source := by simpa only [extChartAt_source, d] using hp
  have hxC : x ∈ c.source := by simpa only [extChartAt_source, c] using hq
  have hz : z ∈ I.symm ⁻¹' (d.symm.trans c).source ∩ range I := by
    have ht : I.symm z = d x := I.left_inv _
    refine ⟨?_, mem_range_self (d x)⟩
    change I.symm z ∈ (d.symm.trans c).source
    rw [ht, OpenPartialHomeomorph.trans_source]
    refine ⟨d.map_source hxD, ?_⟩
    change d.symm (d x) ∈ c.source
    rwa [d.left_inv hxD]
  have hPos := hOriented d (chart_mem_atlas H p) c (chart_mem_atlas H q) z hz
  change 0 < (fderivWithin ℝ ((extChartAt I q) ∘ (extChartAt I p).symm) (range I) z).toLinearMap.det at hPos
  have hDiff := mfderiv_comp_mfderivWithin_of_eq
    (mdifferentiableAt_extChartAt (I := I) (x := q) hxC) (mdifferentiableWithinAt_extChartAt_symm ((extChartAt I p).map_source hp))
    ((I.uniqueMDiffOn z hz.2)) ((extChartAt I p).left_inv hp)
  rw [mfderivWithin_eq_fderivWithin] at hDiff
  change fderivWithin ℝ ((extChartAt I q) ∘ (extChartAt I p).symm) (range I) z =
    (tangentChartCoordinates (I := I) q x).comp (tangentChartLift (I := I) p x) at hDiff
  rwa [hDiff] at hPos

end

end Uniruledness.AbelianCover
