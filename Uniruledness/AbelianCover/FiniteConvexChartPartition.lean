import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Smooth partitions on finite atlases of convex charts
-/

namespace Uniruledness.AbelianCover

open Set
open scoped BigOperators ContDiff Topology

variable {N F J : Type*} [TopologicalSpace N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J]

/-- A finite atlas of convex charts equipped with a smooth subordinate partition. -/
structure FiniteConvexChartPartition (d : J → OpenPartialHomeomorph N F) where
  center : J → N
  center_mem : ∀ j, center j ∈ (d j).source
  convex : ∀ j, Convex ℝ (d j).target
  weight : J → N → ℝ
  weight_nonneg : ∀ j q, 0 ≤ weight j q
  support_subset : ∀ j, tsupport (weight j) ⊆ (d j).source
  sum_one : ∀ q, ∑ j, weight j q = 1
  smooth : ∀ j k, ContDiffOn ℝ ∞ (fun y => weight k ((d j).symm y)) (d j).target

end Uniruledness.AbelianCover
