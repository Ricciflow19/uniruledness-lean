import Uniruledness.AbelianCover.CoordinateProductScalarCurvature
import Uniruledness.AbelianCover.TorpedoScalarCurvatureScaling

/-! Uniform PSC products with a small positive-curvature factor. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private abbrev V (I : Type*) := I → ℝ

set_option maxHeartbeats 1500000 in
/-- Scaling a positive-curvature factor makes its curvature dominate
the second factor uniformly over compact ranges of points and parameters.
The second factor may be an interpolated base metric or a fixed cap. -/
theorem coordinateProductMetric_family_exists_small_positive_factor
    (a : V I → Matrix I I ℝ) (b : X → V J → Matrix J J ℝ)
    {K : Set (V I)} {L : Set (X × V J)} (hK : IsCompact K) (hL : IsCompact L)
    (ha : ∀ x ∈ K, positiveSmoothCoordinateMetricAt a x)
    (hbPD : ∀ p ∈ L, (b p.1 p.2).PosDef)
    (hb : ∀ p ∈ L, ∀ i j, ContDiffAt ℝ ∞ (fun q : X × V J => b q.1 q.2 i j) p) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∀ u z,
      firstCoordinateProjection z ∈ K → (u, secondCoordinateProjection z) ∈ L →
      let g := productCoordinateMetric (fun x => c • a x) (b u)
      positiveSmoothCoordinateMetricAt g z ∧ 1 ≤ coordinateScalarCurvature g (coordinateChristoffel g) z := by
  let R (x : V I) := coordinateScalarCurvature a (coordinateChristoffel a) x
  let S (p : X × V J) := coordinateScalarCurvature (b p.1) (coordinateChristoffel (b p.1)) p.2
  have hRD (x : V I) (hx : x ∈ K) : IsUnit (a x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (ha x hx).1.isUnit
  have hSD (p : X × V J) (hp : p ∈ L) : IsUnit (b p.1 p.2).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hbPD p hp).isUnit
  have hR : ContinuousOn R K := fun x hx =>
    (coordinateScalarCurvature_continuousAt_of_contDiffAt a x
      (fun i j => ((ha x hx).2.1 i j).of_le (by simp)) (hRD x hx)).continuousWithinAt
  have hS : ContinuousOn S L := fun p hp =>
    (coordinateScalarCurvature_family_continuousAt b p
      (fun i j => (hb p hp i j).of_le (by simp)) (hSD p hp)).continuousWithinAt
  have hα : ∃ α : ℝ, 0 < α ∧ ∀ x ∈ K, α ≤ R x := by
    by_cases hNe : K.Nonempty
    · obtain ⟨x, hx, hMin⟩ := hK.exists_isMinOn hNe hR
      exact ⟨R x, (ha x hx).2.2, fun y hy => hMin hy⟩
    · exact ⟨1, zero_lt_one, fun x hx => (hNe ⟨x, hx⟩).elim⟩
  have hB : ∃ B : ℝ, 0 < B ∧ ∀ p ∈ L, 1 - B ≤ S p := by
    by_cases hNe : L.Nonempty
    · obtain ⟨p, _, hMin⟩ := hL.exists_isMinOn hNe hS
      refine ⟨1 + max 0 (-S p), add_pos_of_pos_of_nonneg zero_lt_one (le_max_left _ _), fun q hq => ?_⟩
      have hMin' : S p ≤ S q := hMin hq
      linarith [le_max_right (0 : ℝ) (-S p), hMin']
    · exact ⟨1, zero_lt_one, fun p hp => (hNe ⟨p, hp⟩).elim⟩
  obtain ⟨α, hα, hαR⟩ := hα
  obtain ⟨B, hB, hBS⟩ := hB
  refine ⟨α / B, div_pos hα hB, ?_⟩
  intro c hc hScale u z hx hy
  let x := firstCoordinateProjection z
  let y := secondCoordinateProjection z
  let g (w : V I) := c • a w
  let k := b u
  have hGDP : (g x).PosDef := (ha x hx).1.smul hc
  have hKDP : (k y).PosDef := hbPD (u, y) hy
  have hGReg (i j : I) : ContDiffAt ℝ ∞ (fun w => g w i j) x :=
    contDiffAt_const.mul ((ha x hx).2.1 i j)
  have hKReg (i j : J) : ContDiffAt ℝ ∞ (fun w => k w i j) y :=
    (hb (u, y) hy i j).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hReg : ∀ᶠ w in 𝓝 x, IsUnit (a w).det ∧ ∀ i j, DifferentiableAt ℝ (fun y => a y i j) w :=
    coordinateMatrix_eventually_nonsingular_differentiable
      (fun i j => ((ha x hx).2.1 i j).of_le (by simp)) (hRD x hx)
  have hA : B ≤ c⁻¹ * R x := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc]
    exact (by simpa only [mul_comm] using (le_div_iff₀ hB).mp hScale : B * c ≤ α).trans (hαR x hx)
  have hScalar : 1 ≤ coordinateScalarCurvature (productCoordinateMetric g k)
      (coordinateChristoffel (productCoordinateMetric g k)) z := by
    rw [coordinateScalarCurvature_product_of_contDiffAt g k z
        (fun i j => (hGReg i j).of_le (by simp)) (fun i j => (hKReg i j).of_le (by simp))
        ((Matrix.isUnit_iff_isUnit_det _).mp hGDP.isUnit) (hSD (u, y) hy),
      coordinateScalarCurvature_const_smul c a x hc.ne' hReg]
    change 1 ≤ c⁻¹ * R x + S (u, y)
    linarith [hBS (u, y) hy]
  exact ⟨⟨productCoordinateMetric_posDef g k z hGDP hKDP,
    productCoordinateMetric_contDiffAt g k z ∞ hGReg hKReg, zero_lt_one.trans_le hScalar⟩, hScalar⟩

end

end Uniruledness.AbelianCover
