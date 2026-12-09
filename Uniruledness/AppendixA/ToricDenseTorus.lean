import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Uniruledness.AppendixA.ToricBoundaryPrimes

/-!
# The dense torus and the boundary of the toric scheme
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry

universe u

variable (K : Type u) [Field K]

/-- The coordinate ring of the torus is a localization of a factorial chart ring. -/
theorem torusChart_uniqueFactorization : UniqueFactorizationMonoid (ChartRing K ∅) := by
  let i : MaximalChart := 0
  let hs : chartFacets i ⊆ chartFacets i := Finset.Subset.rfl
  let h : (∅ : Finset (Fin 6)) ⊆ chartFacets i := Finset.empty_subset _
  let _ : UniqueFactorizationMonoid (ChartRing K (chartFacets i)) :=
    (maximalChartRingEquiv K i).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  let _ := (restrictChartRing K h).toRingHom.toAlgebra
  let _ := faceIsLocalization K hs h
  exact UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (faceMonomial K hs ∅))
    (ChartRing K ∅)

private theorem chartRayBasicOpen_iff (i : MaximalChart) (a : Fin 6)
    (x : faceScheme K (chartFacets i)) :
    x ∈ PrimeSpectrum.basicOpen (faceMonomial K (Finset.Subset.rfl : chartFacets i ⊆ _)
        ((chartFacets i).erase a)) ↔
      x ∉ chartRayZero K (Finset.Subset.rfl : chartFacets i ⊆ _) a := by
  let I := (x : PrimeSpectrum (ChartRing K (chartFacets i))).asIdeal
  let r := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a
  change r ∉ I ↔ ¬ (({r} : Set (ChartRing K (chartFacets i))) ⊆ I)
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem maximalChart_torus_iff (i : MaximalChart) (x : faceScheme K (chartFacets i)) :
    maximalChartInclusion K i x ∈ Set.range (torusInclusion K) ↔
      ∀ k : Fin 3, x ∉ chartRayZero K (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i k) := by
  let hs : chartFacets i ⊆ chartFacets i := Finset.Subset.rfl
  let t (k : Fin 3) := (chartFacets i).erase (chartFacet i k)
  have hEmpty : (∅ : Finset (Fin 6)) = t 0 ∩ t 1 ∩ t 2 := by
    fin_cases i <;> decide
  change x ∈ (maximalChartInclusion K i) ⁻¹' Set.range (torusInclusion K) ↔ _
  rw [torusInclusion_range_preimage_chart, faceMap_range K hs, hEmpty]
  simp only [faceBasicOpen_inter K hs, TopologicalSpace.Opens.mem_inf, t]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ k
    fin_cases k
    · exact (chartRayBasicOpen_iff K i (chartFacet i 0) x).mp h0
    · exact (chartRayBasicOpen_iff K i (chartFacet i 1) x).mp h1
    · exact (chartRayBasicOpen_iff K i (chartFacet i 2) x).mp h2
  · intro h
    exact ⟨⟨(chartRayBasicOpen_iff K i (chartFacet i 0) x).mpr (h 0),
      (chartRayBasicOpen_iff K i (chartFacet i 1) x).mpr (h 1)⟩,
      (chartRayBasicOpen_iff K i (chartFacet i 2) x).mpr (h 2)⟩

/-- The complement of the dense torus is exactly the union of the six ray boundaries. -/
theorem mem_torus_iff_avoids_rayBoundaries (x : toricScheme K) :
    x ∈ Set.range (torusInclusion K) ↔ ∀ a : Fin 6, x ∉ rayBoundarySet K a := by
  obtain ⟨i, y, rfl⟩ := maximalCharts_jointlySurjective K x
  rw [maximalChart_torus_iff K i y]
  constructor
  · intro h a ha
    have hy := (maximalChartInclusion_mem_rayBoundarySet_iff K a i y).mp ha
    by_cases hi : a ∈ chartFacets i
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      exact h k hy
    · rw [chartRayZero_eq_empty_of_notMem K Finset.Subset.rfl hi] at hy
      exact hy
  · intro h k hy
    exact h (chartFacet i k) ((maximalChartInclusion_mem_rayBoundarySet_iff K _ i y).mpr hy)

end Uniruledness.AppendixA
