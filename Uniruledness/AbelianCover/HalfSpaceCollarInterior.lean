import Uniruledness.AbelianCover.CompactHalfSpaceCollarStrips
import Uniruledness.AbelianCover.SmoothProductCollarRestriction

/-! Shrink a smooth half-space collar along its time coordinate.
The positive strip lies in the interior of the manifold. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev HalfLine := EuclideanHalfSpace 1
private abbrev H₁ := 𝓡∂ 1

/-- An open time interval containing zero contains a closed
half-space segment of positive length. -/
theorem exists_halfSpaceCollar_closed_radius (V : Opens HalfLine) (hV : (0 : HalfLine) ∈ V) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : HalfLine, u.val 0 ≤ r → u ∈ V := by
  have hOpen : @IsOpen HalfLine (TopologicalSpace.induced (Subtype.val : HalfLine → EuclideanSpace ℝ (Fin 1)) inferInstance)
      (V : Set HalfLine) := V.isOpen
  obtain ⟨O, hO, hEq⟩ := isOpen_induced_iff.mp hOpen
  have hO₀ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ O := by
    change (0 : HalfLine) ∈ Subtype.val ⁻¹' O
    rw [hEq]
    exact hV
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hO₀)
  refine ⟨ε / 2, by positivity, fun u hu => ?_⟩
  change u ∈ (V : Set HalfLine)
  rw [← hEq]
  apply hBall
  rw [mem_ball, dist_zero_right]
  have he : u.val = EuclideanSpace.single 0 (u.val 0) := by
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp
  have hNorm : ‖u.val‖ = u.val 0 := by
    calc
      ‖u.val‖ = ‖EuclideanSpace.single 0 (u.val 0)‖ := congrArg norm he
      _ = u.val 0 := by
        rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg u.property]
  rw [hNorm]
  linarith

/-- A point of the one-dimensional half-space is an interior
point exactly when its coordinate is positive. -/
theorem halfLine_isInteriorPoint_iff (x : HalfLine) :
    H₁.IsInteriorPoint x ↔ 0 < x.val 0 := by
  rw [H₁.isInteriorPoint_iff_not_isBoundaryPoint, H₁.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace, extChartAt_self_apply]
  change ¬0 = x.val 0 ↔ 0 < x.val 0
  exact ⟨fun h => lt_of_le_of_ne x.property h, fun h => ne_of_lt h⟩

variable {E F H K P W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace W] [ChartedSpace K W]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [IsManifold J ∞ W] [BoundarylessManifold I P]
  {V : Opens HalfLine} {U : Opens W}

/-- A smooth half-space collar sends positive time to interior
points and sends zero time to boundary points. -/
theorem smoothHalfSpaceCollar_mem_interior_iff
    (D : (P × V) ≃ₘ^∞⟮I.prod H₁, J⟯ U) (p : P × V) :
    (D p).val ∈ J.interior W ↔ 0 < p.2.val.val 0 := by
  have hL := isLocalDiffeomorph_inclusion_comp_diffeomorph U D p
  have h := hL.isInteriorPoint_iff (by simp)
  change ((I.prod H₁).IsInteriorPoint p ↔ J.IsInteriorPoint (D p).val) at h
  change J.IsInteriorPoint (D p).val ↔ _
  rw [← h]
  change p ∈ (I.prod H₁).interior (P × V) ↔ 0 < p.2.val.val 0
  rw [ModelWithCorners.interior_prod]
  constructor
  · intro hp
    exact (halfLine_isInteriorPoint_iff p.2.val).mp (H₁.isInteriorPoint_iff_isInteriorPoint_val.mp hp.2)
  · intro hp
    exact ⟨BoundarylessManifold.isInteriorPoint, H₁.isInteriorPoint_iff_isInteriorPoint_val.mpr
      ((halfLine_isInteriorPoint_iff p.2.val).mpr hp)⟩

/-- The restricted open collar at strictly positive times lies
wholly inside the manifold. -/
theorem restrictedPositiveHalfSpaceCollar_subset_interior
    (D : (P × V) ≃ₘ^∞⟮I.prod H₁, J⟯ U) (r : ℝ) :
    (restrictedSmoothProductCollarRegion D (positiveHalfCollarInterval r) : Set W) ⊆ J.interior W := by
  rintro _ ⟨x, ⟨p, hp, rfl⟩, rfl⟩
  have hp' : 0 < p.2.val.val 0 ∧ p.2.val.val 0 < r := hp
  exact (smoothHalfSpaceCollar_mem_interior_iff D p).mpr hp'.1

end

end Uniruledness.AbelianCover
