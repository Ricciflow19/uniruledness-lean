import Uniruledness.AbelianCover.RelativeCechOne
import Uniruledness.AbelianCover.RelativeCechTwo

/-!
# Weightwise vanishing in relative Čech degrees one and two
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

private abbrev fullExcludedComplex := excludedCechFaces (Finset.univ : Finset (Fin 6))
private abbrev rayZeroTriangle := chartsContainingRay 0
private abbrev puncturedFullComplex := fullExcludedComplex.erase rayZeroTriangle

private theorem rayZeroTriangle_card : rayZeroTriangle.card = 3 := by decide

private theorem rayZeroTriangle_unique_star :
    ∀ a : Fin 6, rayZeroTriangle ⊆ chartsContainingRay a → a = 0 := by decide

private theorem rayZeroTriangle_maximal (T : Finset MaximalChart)
    (hT : T ∈ fullExcludedComplex) (hSub : rayZeroTriangle ⊆ T) : T = rayZeroTriangle := by
  rw [fullExcludedComplex, excludedCechFaces, Finset.mem_biUnion] at hT
  obtain ⟨a, _, hTa⟩ := hT
  have hSubset := Finset.mem_powerset.mp (Finset.mem_erase.mp hTa).2
  have ha := rayZeroTriangle_unique_star a (hSub.trans hSubset)
  subst a
  exact Finset.Subset.antisymm hSubset hSub

private theorem mem_puncturedFullComplex_iff {S : Finset MaximalChart} (hS : S.card ≤ 2) :
    S ∈ puncturedFullComplex ↔ S ∈ fullExcludedComplex := by
  rw [Finset.mem_erase]
  have hn : S ≠ rayZeroTriangle := by
    intro h
    rw [h, rayZeroTriangle_card] at hS
    omega
  simp [hn]

private theorem puncturedFullComplex_closedUnderFaces :
    CechClosedUnderFaces puncturedFullComplex := by
  intro S T hT hS hST
  obtain ⟨hn, hT'⟩ := Finset.mem_erase.mp hT
  refine Finset.mem_erase.mpr ⟨?_, excludedCechFaces_closedUnderFaces _ hT' hS hST⟩
  intro h
  exact hn (rayZeroTriangle_maximal T hT' (h ▸ hST))

private theorem pair_card_le_two (x y : MaximalChart) : ({x, y} : Finset MaximalChart).card ≤ 2 := by
  by_cases h : x = y
  · subst y
    simp
  · rw [Finset.card_insert_of_notMem (by simp [h])]
    simp

/-- In relative degree one, every cocycle at a weight of `-kH` has a
primitive vanishing on the omitted charts. -/
theorem negativeHRelativeCechOne_exact {M : Type*} [AddCommGroup M]
    (k : ℤ) (hk : 0 < k) (m : Ray)
    (b : MaximalChart → MaximalChart → M)
    (hb : ∀ x y z, b x z = b x y + b y z)
    (hZero : ∀ x y, {x, y} ∈ excludedCechFaces (negativeHBadRays k m) → b x y = 0) :
    ∃ f : MaximalChart → M,
      (∀ x, {x} ∈ excludedCechFaces (negativeHBadRays k m) → f x = 0) ∧
      (∀ x y, b x y = f y - f x) := by
  by_cases h : negativeHBadRays k m = Finset.univ
  · rw [h] at hZero ⊢
    obtain ⟨a, ha⟩ := fullExcludedCech_withoutRayZeroFacet_collapses
    have hZero' : ∀ x y, {x, y} ∈ puncturedFullComplex → b x y = 0 :=
      fun x y hxy => hZero x y (Finset.mem_erase.mp hxy).2
    obtain ⟨f, hf, hPrimitive⟩ := relativeCechOne_exact_of_dominatedCollapses ha b hb hZero'
    refine ⟨f, fun x hx => hf x ((mem_puncturedFullComplex_iff ?_).mpr hx), hPrimitive⟩
    simp
  · obtain ⟨a, ha⟩ := negativeHExcludedCech_collapses k hk m h
    exact relativeCechOne_exact_of_dominatedCollapses ha b hb hZero

/-- In relative degree two, every cocycle at a weight of `-kH` has a
primitive vanishing on omitted overlaps. -/
theorem negativeHRelativeCechTwo_exact {M : Type*} [AddCommGroup M]
    (k : ℤ) (hk : 0 < k) (m : Ray)
    (b : MaximalChart → MaximalChart → MaximalChart → M)
    (hb : ∀ x y z w, b y z w - b x z w + b x y w - b x y z = 0)
    (hZero : ∀ x y z, {x, y, z} ∈ excludedCechFaces (negativeHBadRays k m) → b x y z = 0) :
    ∃ c : MaximalChart → MaximalChart → M,
      (∀ x y, {x, y} ∈ excludedCechFaces (negativeHBadRays k m) → c x y = 0) ∧
      (∀ x y z, b x y z = c y z - c x z + c x y) := by
  by_cases h : negativeHBadRays k m = Finset.univ
  · rw [h] at hZero ⊢
    obtain ⟨a, ha⟩ := fullExcludedCech_withoutRayZeroFacet_collapses
    have hZero' : ∀ x y z, {x, y, z} ∈ puncturedFullComplex → b x y z = 0 :=
      fun x y z hxyz => hZero x y z (Finset.mem_erase.mp hxyz).2
    obtain ⟨c, hc, hPrimitive⟩ := relativeCechTwo_exact_of_dominatedCollapses
      puncturedFullComplex_closedUnderFaces ha b hb hZero'
    exact ⟨c, fun x y hxy => hc x y ((mem_puncturedFullComplex_iff (pair_card_le_two x y)).mpr hxy),
      hPrimitive⟩
  · obtain ⟨a, ha⟩ := negativeHExcludedCech_collapses k hk m h
    exact relativeCechTwo_exact_of_dominatedCollapses (excludedCechFaces_closedUnderFaces _) ha b hb hZero

end Uniruledness.AbelianCover
