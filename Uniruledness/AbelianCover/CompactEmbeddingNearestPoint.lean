import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Maps.Basic

/-! A compact embedded space admits nearest-point selections. At
every point where the minimum is unique, such a selection is continuous. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology

noncomputable section

variable {M E : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
  [MetricSpace E]

private theorem compact_exists_nearestPoint (e : C(M, E)) (y : E) :
    ∃ p : M, ∀ q, dist y (e p) ≤ dist y (e q) := by
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_const.dist e.continuous).continuousOn
  exact ⟨p, fun q => hp (mem_univ q)⟩

/-- Choose a point of the compact domain minimizing ambient distance. -/
def compactNearestPoint (e : C(M, E)) (y : E) : M := (compact_exists_nearestPoint e y).choose

theorem compactNearestPoint_minimal (e : C(M, E)) (y : E) (p : M) :
    dist y (e (compactNearestPoint e y)) ≤ dist y (e p) :=
  (compact_exists_nearestPoint e y).choose_spec p


/-- A nearest point selection of an injective map is a left inverse
on its image. -/
theorem compactNearestPoint_leftInverse (e : C(M, E)) (he : Injective e) :
    LeftInverse (compactNearestPoint e) e := by
  intro p
  have h := compactNearestPoint_minimal e (e p) p
  rw [dist_self] at h
  exact he (dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm

/-- Compact nearest-point selections are continuous at ambient
points with a unique minimizer. -/
theorem compactNearestPoint_continuousAt_of_unique (e : C(M, E)) (y : E)
    (hUnique : ∀ p, dist y (e p) = dist y (e (compactNearestPoint e y)) →
      p = compactNearestPoint e y) :
    ContinuousAt (compactNearestPoint e) y := by
  let r := compactNearestPoint e
  rw [ContinuousAt, _root_.tendsto_nhds]
  intro U hOpen hU
  by_cases hNE : Uᶜ.Nonempty
  · obtain ⟨p, hp, hMin⟩ := hOpen.isClosed_compl.isCompact.exists_isMinOn hNE
      (continuous_const.dist e.continuous).continuousOn
    have hStrict : dist y (e (r y)) < dist y (e p) := by
      refine lt_of_le_of_ne (compactNearestPoint_minimal e y p) (fun he => ?_)
      exact hp ((hUnique p he.symm).symm ▸ hU)
    have hδ : 0 < (dist y (e p) - dist y (e (r y))) / 3 := by linarith
    filter_upwards [Metric.ball_mem_nhds y hδ] with z hz
    by_contra hZU
    have hDist : dist z y < (dist y (e p) - dist y (e (r y))) / 3 := mem_ball.mp hz
    have hBound : dist y (e (r z)) ≤ dist y (e (r y)) + 2 * dist z y := by
      calc
        dist y (e (r z)) ≤ dist y z + dist z (e (r z)) := dist_triangle _ _ _
        _ ≤ dist y z + dist z (e (r y)) := by linarith [compactNearestPoint_minimal e z (r y)]
        _ ≤ dist y z + (dist z y + dist y (e (r y))) :=
          by linarith [dist_triangle z y (e (r y))]
        _ = _ := by rw [dist_comm y z]; ring
    have hLower : dist y (e p) ≤ dist y (e (r z)) := hMin hZU
    linarith
  · exact Eventually.of_forall fun z => not_not.mp (fun h => hNE ⟨r z, h⟩)

/-- For an injective map, closest-point selection is continuous at
every point of the embedded image. -/
theorem compactNearestPoint_continuousAt_image (e : C(M, E)) (he : Injective e) (p : M) :
    ContinuousAt (compactNearestPoint e) (e p) := by
  apply compactNearestPoint_continuousAt_of_unique
  intro q h
  rw [compactNearestPoint_leftInverse e he p, dist_self] at h
  rw [compactNearestPoint_leftInverse e he p]
  exact he (dist_eq_zero.mp h).symm

/-- Near an embedded point, every competing point at least as close
to the ambient parameter lies in any prescribed neighborhood of the
embedded point in the domain. -/
theorem compact_eventually_all_nearestPoints_mem (e : C(M, E)) (he : Injective e)
    (p : M) {U : Set M} (hOpen : IsOpen U) (hp : p ∈ U) :
    ∀ᶠ y in 𝓝 (e p), ∀ q, dist y (e q) ≤ dist y (e p) → q ∈ U := by
  by_cases hNE : Uᶜ.Nonempty
  · obtain ⟨z, hz, hMin⟩ := hOpen.isClosed_compl.isCompact.exists_isMinOn hNE
      (continuous_const.dist e.continuous).continuousOn
    have hPos : 0 < dist (e p) (e z) :=
      dist_pos.mpr (fun h => hz ((he h) ▸ hp))
    filter_upwards [Metric.ball_mem_nhds (e p) (show 0 < dist (e p) (e z) / 3 by linarith)]
      with y hy q hq
    by_contra hOutside
    have hLower : dist (e p) (e z) ≤ dist (e p) (e q) := hMin hOutside
    have hNear := mem_ball.mp hy
    have hUpper := dist_triangle (e p) y (e q)
    rw [dist_comm (e p) y] at hUpper
    linarith
  · exact Eventually.of_forall fun y q hq => not_not.mp (fun hq' => hNE ⟨q, hq'⟩)

end

end Uniruledness.AbelianCover
