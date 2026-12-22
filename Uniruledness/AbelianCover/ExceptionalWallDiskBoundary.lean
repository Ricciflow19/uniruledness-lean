import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The two maps of the equator into closed unit disks
-/

namespace Uniruledness.AbelianCover

noncomputable section

private abbrev D := Metric.closedBall (0 : ℂ) 1
private abbrev S := Metric.sphere (0 : ℂ) 1

theorem exceptionalWallBoundary_ne_zero (z : S) : z.val ≠ 0 := by
  have hUnit : ‖z.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using z.property
  intro h
  simpa [h] using hUnit

/-- The equator embedded in the left closed disc. -/
def exceptionalWallLeftBoundary : C(S, D) :=
  ⟨fun z => ⟨z.val, Metric.sphere_subset_closedBall z.property⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The equator embedded in the right closed disc by inversion. -/
def exceptionalWallRightBoundary : C(S, D) := by
  have hMem (z : S) : z.val⁻¹ ∈ D := by
    have hUnit : ‖z.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using z.property
    simp [Metric.mem_closedBall, dist_zero_right, norm_inv, hUnit]
  exact ⟨fun z => ⟨z.val⁻¹, hMem z⟩,
    ((continuous_subtype_val : Continuous (fun z : S => z.val)).inv₀ exceptionalWallBoundary_ne_zero).subtype_mk
      hMem⟩

end

end Uniruledness.AbelianCover
