import Uniruledness.AppendixA.FixedIntersections
import Uniruledness.AppendixA.WallPairing

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

private theorem distinctBoundaryCubic (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    appendixACubicIntersections.degree (boundaryClass a) (boundaryClass b) (boundaryClass c) =
      if ∃ i : MaximalChart, chartFacets i = ({a, b, c} : Finset (Fin 6)) then 1 else 0 := by
  revert hab hac hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- For three distinct boundary divisors, the arithmetic cubic agrees with the degree of the
scheme-theoretic intersection, which is a single base point or the empty scheme. -/
theorem distinctBoundaryCubic_geometry (R : Type*) [CommRing R] [IsDomain R]
    (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let d := appendixACubicIntersections.degree (boundaryClass a) (boundaryClass b) (boundaryClass c)
    (d = 1 ∧ ∃ e : boundaryIntersection R ({a, b, c} : Finset (Fin 6)) ≅ Spec (CommRingCat.of R),
      boundaryIntersectionInclusion R {a, b, c} ≫ toricStructureMap R = e.hom) ∨
    (d = 0 ∧ Nonempty (IsInitial (boundaryIntersection R ({a, b, c} : Finset (Fin 6))))) := by
  have hd := distinctBoundaryCubic a b c hab hac hbc
  by_cases h : ∃ i : MaximalChart, chartFacets i = ({a, b, c} : Finset (Fin 6))
  · left
    refine ⟨by simpa [h] using hd, ?_⟩
    obtain ⟨i, hi⟩ := h
    simpa only [hi] using maximalBoundaryIntersection_spec R i
  · right
    refine ⟨by simpa [h] using hd, boundaryIntersection_not_face_initial R _ ?_⟩
    intro hsub
    obtain ⟨i, hi⟩ := hsub
    have hcard : ({a, b, c} : Finset (Fin 6)).card = 3 := by
      simp [Finset.card_insert_of_notMem, hab, hac, hbc]
    exact h ⟨i, (Finset.eq_of_subset_of_card_le hi (by rw [chartFacets_card, hcard])).symm⟩

end Uniruledness.AppendixA
