import Uniruledness.AbelianCover.NegativeHWeightMasks
import Uniruledness.AppendixA.ToricSections

/-!
# The bad-ray masks detect regular monomials on all toric intersections
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

/-- In the frame for `-kD₅`, a Laurent monomial is regular on a face
chart precisely when that face contains none of its bad rays. -/
theorem negativeHWeight_regular_on_face (K : Type*) [Field K]
    (k : ℤ) (m : Ray) {s : Finset (Fin 6)} {i : MaximalChart} (hi : s ⊆ chartFacets i) :
    AddMonoidAlgebra.single (![m.x, m.y, m.z] : Character) (1 : K) ∈
      Set.range (sectionOnTorus K (liftCoordinates ⟨0, 0, -k⟩) i s) ↔
      Disjoint s (negativeHBadRays k m) := by
  let w : Character := ![m.x, m.y, m.z]
  let d := liftCoordinates ⟨0, 0, -k⟩
  let t : TorusRing K := AddMonoidAlgebra.single w 1
  have hd (a : Fin 6) : d a = if a = 5 then -k else 0 := by
    fin_cases a <;> simp [d, liftCoordinates]
  have hTest (a : Fin 6) : rayPairing a w + d a = (ray a).dot m - (if a = 5 then k else 0) := by
    have hw : rayPairing a w = (ray a).dot m := rfl
    by_cases ha : a = 5 <;> simp only [hw, hd, ha, ↓reduceIte, sub_zero, add_zero, sub_eq_add_neg]
  change t ∈ Set.range (sectionOnTorus K d i s) ↔ _
  rw [mem_range_sectionOnTorus_iff K d hi]
  constructor
  · intro h
    refine Finset.disjoint_left.mpr fun a ha hb => ?_
    have hw : w ∈ t.coeff.support := by
      rw [Finsupp.mem_support_iff]
      simp [t, AddMonoidAlgebra.coeff_single]
    have hNonneg := h w hw a ha
    rw [hTest] at hNonneg
    exact (not_lt_of_ge hNonneg) (Finset.mem_filter.mp hb).2
  · intro h u hu a ha
    have hwu : u = w := by
      by_contra hne
      rw [Finsupp.mem_support_iff] at hu
      apply hu
      simp [t, AddMonoidAlgebra.coeff_single, hne, Ne.symm hne]
    subst u
    rw [hTest]
    by_contra! hlt
    exact Finset.disjoint_left.mp h ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)

end Uniruledness.AbelianCover
