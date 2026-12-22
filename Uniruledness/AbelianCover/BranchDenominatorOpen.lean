import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Uniruledness.AbelianCover.BranchData

/-!
# Choose a denominator on a principal open
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {R : Type*} [CommRing R]

/-- A finite collection of branch sections with empty common zero set has a
nonvanishing section at each prime. -/
theorem exists_branchSection_notMem (s : Fin 4 → R) (p : PrimeSpectrum R)
    (hCover : Ideal.span (Set.range s) = ⊤) : ∃ i, s i ∉ p.asIdeal := by
  by_contra! h
  have hp : Ideal.span (Set.range s) ≤ p.asIdeal := Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact h i)
  rw [hCover] at hp
  exact p.isPrime.ne_top (top_unique hp)

/-- The product of the sections that do not vanish at the given prime. -/
def branchNonvanishingProduct (s : Fin 4 → R) (p : PrimeSpectrum R) : R := by
  classical
  exact ∏ i ∈ Finset.univ.filter (fun i => s i ∉ p.asIdeal), s i

theorem branchNonvanishingProduct_notMem (s : Fin 4 → R) (p : PrimeSpectrum R) :
    branchNonvanishingProduct s p ∉ p.asIdeal := by
  classical
  intro h
  obtain ⟨i, hi, hsi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
  exact (Finset.mem_filter.mp hi).2 hsi

/-- All sections nonvanishing at the chosen prime are units on this principal open. -/
theorem branchSection_isUnit_on_nonvanishingOpen (s : Fin 4 → R) (p : PrimeSpectrum R)
    (i : Fin 4) (hi : s i ∉ p.asIdeal) :
    IsUnit (algebraMap R (Localization.Away (branchNonvanishingProduct s p)) (s i)) := by
  classical
  let d := branchNonvanishingProduct s p
  let A := Localization.Away d
  have hDvd : s i ∣ d :=
    Finset.dvd_prod_of_mem s (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  exact isUnit_of_dvd_unit (map_dvd (algebraMap R A) hDvd) (IsLocalization.Away.algebraMap_isUnit d)

/-- When the fourfold intersection is empty, one can choose an invertible
denominator on the same open as all inactive branch sections. -/
theorem branchDenominator_on_nonvanishingOpen (s : Fin 4 → R) (p : PrimeSpectrum R)
    (hCover : Ideal.span (Set.range s) = ⊤) :
    ∃ (j : Fin 4) (v : (Localization.Away (branchNonvanishingProduct s p))ˣ),
      s j ∉ p.asIdeal ∧
        algebraMap R (Localization.Away (branchNonvanishingProduct s p)) (s j) = ↑v := by
  obtain ⟨j, hj⟩ := exists_branchSection_notMem s p hCover
  have h := branchSection_isUnit_on_nonvanishingOpen s p j hj
  exact ⟨j, h.unit, hj, h.unit_spec.symm⟩

end

end Uniruledness.AbelianCover
