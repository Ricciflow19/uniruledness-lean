import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic

/-! Slightly enlarging the closed band between two isolated
consecutive critical values preserves its critical set. -/

namespace Uniruledness.AbelianCover

open Metric Set

/-- If a finite set has two consecutive points at distinct
heights and no other points at the same heights, slightly
enlarging the height interval adds no points. -/
theorem exists_wider_band_with_two_critical_points
    {M : Type*} (f : M → ℝ) {C : Set M} (hC : C.Finite)
    {p q : M} (hpq : f p < f q)
    (hOnly : ∀ x ∈ C, f x ∈ Icc (f p) (f q) → x = p ∨ x = q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ Ioc (0 : ℝ) ε, ∀ x ∈ C, f x ∈ Icc (f p - η) (f q + η) → x = p ∨ x = q := by
  let A := f '' (C \ {p, q})
  have hA : A.Finite := (hC.subset sdiff_subset).image f
  have hIn (v : ℝ) (hv : v ∈ Icc (f p) (f q)) : v ∈ Aᶜ := by
    rintro ⟨x, hx, he⟩
    exact hx.2 (by simpa only [mem_insert_iff, mem_singleton_iff] using hOnly x hx.1 (he ▸ hv))
  obtain ⟨δp, hδp, hBallP⟩ := Metric.mem_nhds_iff.mp
    (hA.isClosed.isOpen_compl.mem_nhds (hIn _ ⟨le_rfl, hpq.le⟩))
  obtain ⟨δq, hδq, hBallQ⟩ := Metric.mem_nhds_iff.mp
    (hA.isClosed.isOpen_compl.mem_nhds (hIn _ ⟨hpq.le, le_rfl⟩))
  let η := min ε (min (δp / 2) (δq / 2))
  have hηp : η ≤ δp / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηq : η ≤ δq / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, ⟨lt_min hε (lt_min (half_pos hδp) (half_pos hδq)), min_le_left _ _⟩, ?_⟩
  intro x hx hHeight
  by_contra h
  have hxA : f x ∈ A := ⟨x, ⟨hx, by simpa only [mem_insert_iff, mem_singleton_iff]⟩, rfl⟩
  by_cases hLower : f x < f p
  · have hxB : f x ∈ ball (f p) δp := by
      rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hLower)]
      linarith [hHeight.1]
    exact (show f x ∈ Aᶜ from hBallP hxB) hxA
  by_cases hUpper : f q < f x
  · have hxB : f x ∈ ball (f q) δq := by
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hUpper)]
      linarith [hHeight.2]
    exact (show f x ∈ Aᶜ from hBallQ hxB) hxA
  exact hIn _ ⟨le_of_not_gt hLower, le_of_not_gt hUpper⟩ hxA

/-- A finite critical set and strict slope on the regular part of a
wide band give a smaller wide band with strict slope off the two endpoints. -/
theorem exists_wider_band_with_positive_regular_slope
    {M : Type*} (f slope : M → ℝ) {C : Set M} (hC : C.Finite)
    {p q : M} (hpq : f p < f q)
    (hOnly : ∀ x ∈ C, f x ∈ Icc (f p) (f q) → x = p ∨ x = q)
    (hWide : ∃ ε > 0, ∀ x, f x ∈ Icc (f p - ε) (f q + ε) → x ∉ C → 0 < slope x) :
    ∃ η > 0, ∀ x, f x ∈ Icc (f p - η) (f q + η) → x ≠ p → x ≠ q → 0 < slope x := by
  obtain ⟨ε, hε, hPos⟩ := hWide
  obtain ⟨η, hη, hIso⟩ := exists_wider_band_with_two_critical_points f hC hpq hOnly hε
  refine ⟨η, hη.1, fun x hx hxp hxq => hPos x ?_ (fun h => (hIso x h hx).elim hxp hxq)⟩
  exact Icc_subset_Icc (sub_le_sub_left hη.2 _) (add_le_add_right hη.2 _) hx

end Uniruledness.AbelianCover
