import Uniruledness.AbelianCover.CoordinateProductScalarCurvature
import Uniruledness.AbelianCover.TorpedoScalarCurvatureScaling

/-! Positive scalar curvature of a scaled torpedo cap times a base metric. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem torpedoScalarCurvature_scaled (c : ℝ) (hc : 0 < c) (x : I → ℝ) :
    coordinateScalarCurvature (fun y => c • torpedoConformalMetric y)
      (coordinateChristoffel (fun y => c • torpedoConformalMetric y)) x =
      c⁻¹ * coordinateScalarCurvature torpedoConformalMetric (coordinateChristoffel torpedoConformalMetric) x :=
  coordinateScalarCurvature_const_smul c torpedoConformalMetric x hc.ne'
    (.of_forall fun y => ⟨(Matrix.isUnit_iff_isUnit_det _).mp (torpedoConformalMetric_posDef y).isUnit,
      fun i j => (torpedoConformalMetric_contDiff i j).contDiffAt.differentiableAt (by simp)⟩)

/-- A sufficiently small torpedo normal factor gives a smooth positive
scalar curvature product metric over compact parts of any smooth base
metric. The same conclusion holds for every smaller positive scale. -/
theorem torpedoProductMetric_exists_small_scale_positive
    (g : (J → ℝ) → Matrix J J ℝ) (hI : 3 ≤ Fintype.card I)
    {K : Set (I → ℝ)} {L : Set (J → ℝ)} (hK : IsCompact K) (hL : IsCompact L)
    (hg : ∀ y ∈ L, (g y).PosDef)
    (hgSmooth : ∀ y ∈ L, ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∀ z : I ⊕ J → ℝ,
      firstCoordinateProjection z ∈ K → secondCoordinateProjection z ∈ L →
      positiveSmoothCoordinateMetricAt (productCoordinateMetric (fun y => c • torpedoConformalMetric y) g) z := by
  let R (y : J → ℝ) := coordinateScalarCurvature g (coordinateChristoffel g) y
  have hRDet (y : J → ℝ) (hy : y ∈ L) : IsUnit (g y).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hg y hy).isUnit
  have hRReg (y : J → ℝ) (hy : y ∈ L) (i j : J) : ContDiffAt ℝ 2 (fun z => g z i j) y :=
    (hgSmooth y hy i j).of_le (by simp)
  have hLower : ∃ A : ℝ, ∀ y ∈ L, A ≤ R y := by
    by_cases hNonempty : L.Nonempty
    · have hC : ContinuousOn R L := fun y hy =>
        (coordinateScalarCurvature_continuousAt_of_contDiffAt g y (hRReg y hy) (hRDet y hy)).continuousWithinAt
      obtain ⟨y, _, hY⟩ := hL.exists_isMinOn hNonempty hC
      exact ⟨R y, fun _ hz => hY hz⟩
    · exact ⟨0, fun y hy => (hNonempty ⟨y, hy⟩).elim⟩
  obtain ⟨A, hA⟩ := hLower
  let B := 1 + max 0 (-A)
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (le_max_left _ _)
  obtain ⟨c₀, hc₀, _, hCap⟩ := torpedoConformalMetric_exists_rescale_scalarCurvature_ge hI hK hB
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc hcLe z hx hy
  let x := firstCoordinateProjection z
  let y := secondCoordinateProjection z
  let cap (p : I → ℝ) := c • torpedoConformalMetric p
  have hPD : (cap x).PosDef := (torpedoConformalMetric_posDef x).smul hc
  have hSmooth (i j : I) : ContDiffAt ℝ ∞ (fun p => cap p i j) x :=
    contDiffAt_const.mul (torpedoConformalMetric_contDiff i j).contDiffAt
  refine ⟨productCoordinateMetric_posDef cap g z hPD (hg y hy),
    productCoordinateMetric_contDiffAt cap g z ∞ hSmooth (hgSmooth y hy), ?_⟩
  rw [coordinateScalarCurvature_product_of_contDiffAt cap g z (fun i j => (hSmooth i j).of_le (by simp))
    (hRReg y hy) ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit) (hRDet y hy)]
  change 0 < coordinateScalarCurvature cap (coordinateChristoffel cap) x + R y
  have hCmp : B ≤ coordinateScalarCurvature cap (coordinateChristoffel cap) x := by
    have hBound := hCap x hx
    rw [torpedoScalarCurvature_scaled c₀ hc₀] at hBound
    change B ≤ coordinateScalarCurvature (fun p => c • torpedoConformalMetric p)
      (coordinateChristoffel (fun p => c • torpedoConformalMetric p)) x
    rw [torpedoScalarCurvature_scaled c hc]
    exact hBound.trans (mul_le_mul_of_nonneg_right
      (inv_le_inv₀ hc₀ hc |>.mpr hcLe) (torpedoConformalMetric_scalarCurvature_pos hI x).le)
  have hBA : 1 ≤ B + A := by dsimp [B]; linarith [le_max_right (0 : ℝ) (-A)]
  exact zero_lt_one.trans_le (hBA.trans (add_le_add hCmp (hA y hy)))

end

end Uniruledness.AbelianCover
