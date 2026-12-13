import Uniruledness.AbelianCover.CoordinateMetricConstantScaling
import Uniruledness.AbelianCover.ParametricCoordinateScalarCurvature
import Uniruledness.AbelianCover.TorpedoConformalScalarCurvature

/-!
# Large positive scalar curvature on compact parts of the cap
-/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev V := I → ℝ

private theorem torpedoConformalMetric_isUnit_det (x : V (I := I)) :
    IsUnit (torpedoConformalMetric x).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (torpedoConformalMetric_posDef x).isUnit

private theorem torpedoConformalMetric_scalarCurvature_continuous :
    Continuous fun x : V (I := I) =>
      coordinateScalarCurvature torpedoConformalMetric (coordinateChristoffel torpedoConformalMetric) x := by
  rw [continuous_iff_continuousAt]
  intro x
  have h := coordinateScalarCurvature_family_continuousAt (fun _ : ℝ => torpedoConformalMetric) (0, x)
    (fun i j => ((torpedoConformalMetric_contDiff i j).of_le (by simp)).contDiffAt.comp
      (0, x) contDiffAt_snd) (torpedoConformalMetric_isUnit_det x)
  exact h.comp (continuousAt_const.prodMk continuousAt_id)

/-- One positive scaling constant makes the metric smooth and positive
definite everywhere and gives a prescribed scalar-curvature lower bound
on the compact set. -/
theorem torpedoConformalMetric_exists_rescale_scalarCurvature_ge (hI : 3 ≤ Fintype.card I)
    {K : Set (V (I := I))} (hK : IsCompact K) {B : ℝ} (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧
      (∀ x, positiveSmoothCoordinateMetricAt (fun y : V (I := I) => c • torpedoConformalMetric y) x) ∧
      ∀ x ∈ K,
        B ≤ coordinateScalarCurvature (fun y => c • torpedoConformalMetric y)
          (coordinateChristoffel (fun y => c • torpedoConformalMetric y)) x := by
  let R := fun x : V (I := I) => coordinateScalarCurvature torpedoConformalMetric
    (coordinateChristoffel torpedoConformalMetric) x
  obtain ⟨x₀, _, hMin⟩ := (hK.insert (0 : V (I := I))).exists_isMinOn
    (Set.insert_nonempty _ _) (torpedoConformalMetric_scalarCurvature_continuous (I := I)).continuousOn
  have hR (x : V (I := I)) : 0 < R x := torpedoConformalMetric_scalarCurvature_pos hI x
  let c := R x₀ / B
  have hc : 0 < c := div_pos (hR x₀) hB
  have hScale (x : V (I := I)) :
      coordinateScalarCurvature (fun y => c • torpedoConformalMetric y)
        (coordinateChristoffel (fun y => c • torpedoConformalMetric y)) x = c⁻¹ * R x :=
    coordinateScalarCurvature_const_smul c torpedoConformalMetric x hc.ne'
      (.of_forall fun y => ⟨torpedoConformalMetric_isUnit_det y, fun i j =>
        (torpedoConformalMetric_contDiff i j).contDiffAt.differentiableAt (by simp)⟩)
  refine ⟨c, hc, fun x => ⟨(torpedoConformalMetric_posDef x).smul hc, ?_, ?_⟩, ?_⟩
  · intro i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact contDiffAt_const.mul (torpedoConformalMetric_contDiff i j).contDiffAt
  · rw [hScale]
    exact mul_pos (inv_pos.mpr hc) (hR x)
  · intro x hx
    rw [hScale, ← div_eq_inv_mul]
    apply (le_div_iff₀ hc).mpr
    change B * (R x₀ / B) ≤ R x
    calc
      B * (R x₀ / B) = R x₀ := by field_simp [hB.ne']
      _ ≤ R x := hMin (Set.mem_insert_of_mem _ hx)

end

end Uniruledness.AbelianCover
