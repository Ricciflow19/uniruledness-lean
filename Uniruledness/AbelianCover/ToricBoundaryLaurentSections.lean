import Uniruledness.AbelianCover.ToricBoundaryResidueRings
import Uniruledness.AbelianCover.ToricBoundaryResidueWeights
import Uniruledness.AppendixA.ToricSections

/-!
# Laurent expansions of twisted toric boundary sections
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable (R : Type*) [CommRing R]

private def boundarySectionWeight (d : InvariantDivisor) (i : MaximalChart)
    (s : Finset (Fin 6)) (a : Fin 6) : boundaryFaceMonoid s a ↪ Character where
  toFun m := sectionWeight d i s m.val
  inj' _ _ h := Subtype.ext ((sectionWeight d i s).injective h)

/-- Read the residue ring in the Laurent frame of the twisted line bundle. -/
noncomputable def boundarySectionOnTorus (d : InvariantDivisor) (i : MaximalChart)
    (s : Finset (Fin 6)) (a : Fin 6) : BoundaryFaceRing R s a →+ TorusRing R where
  toFun := AddMonoidAlgebra.mapDomain (boundarySectionWeight d i s a)
  map_zero' := AddMonoidAlgebra.mapDomain_zero _
  map_add' := AddMonoidAlgebra.mapDomain_add _

private theorem mem_range_boundarySectionWeight_iff (d : InvariantDivisor)
    {i : MaximalChart} {s : Finset (Fin 6)} (hi : s ⊆ chartFacets i) {a : Fin 6} (ha : a ∈ s)
    (m : Character) :
    m ∈ Set.range (boundarySectionWeight d i s a) ↔
      rayPairing a m + d a = 0 ∧ ∀ b ∈ s, 0 ≤ rayPairing b m + d b := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨?_, (mem_range_sectionWeight_iff d hi _).mp ⟨q.val, rfl⟩⟩
    change rayPairing a ((q.val : Character) - divisorLocalCharacter d i) + d a = 0
    rw [map_sub, divisorLocalCharacter_pairing d i (hi ha), sub_add_cancel]
    exact q.property
  · rintro ⟨hZero, hNonnegative⟩
    obtain ⟨q, hq⟩ := (mem_range_sectionWeight_iff d hi m).mpr hNonnegative
    rw [← hq] at hZero
    change rayPairing a ((q : Character) - divisorLocalCharacter d i) + d a = 0 at hZero
    rw [map_sub, divisorLocalCharacter_pairing d i (hi ha), sub_add_cancel] at hZero
    exact ⟨⟨q, hZero⟩, hq⟩

theorem mem_range_boundarySectionOnTorus_iff (d : InvariantDivisor)
    {i : MaximalChart} {s : Finset (Fin 6)} (hi : s ⊆ chartFacets i) {a : Fin 6} (ha : a ∈ s)
    (f : TorusRing R) :
    f ∈ Set.range (boundarySectionOnTorus R d i s a) ↔
      ∀ m ∈ f.coeff.support, rayPairing a m + d a = 0 ∧ ∀ b ∈ s, 0 ≤ rayPairing b m + d b := by
  let e := boundarySectionWeight d i s a
  constructor
  · rintro ⟨x, rfl⟩ m hm
    change m ∈ (Finsupp.mapDomain e x.coeff).support at hm
    rw [Finsupp.support_mapDomain_embedding] at hm
    obtain ⟨q, _, hq⟩ := Finset.mem_map.mp hm
    exact (mem_range_boundarySectionWeight_iff d hi ha m).mp ⟨q, hq⟩
  · intro h
    have hs : ↑f.coeff.support ⊆ Set.range e := fun m hm =>
      (mem_range_boundarySectionWeight_iff d hi ha m).mpr (h m hm)
    exact ⟨AddMonoidAlgebra.comapDomain e e.injective f,
      AddMonoidAlgebra.mapDomain_comapDomain hs e.injective⟩

set_option backward.isDefEq.respectTransparency false in
/-- A Laurent polynomial is regular on every chart of the twisted
boundary precisely when its support has order zero on that boundary
and nonnegative orders on all rays of its star. -/
theorem boundaryLaurentSection_negH_iff (k : ℤ) (a : Fin 6) (f : TorusRing R) :
    (∀ i : MaximalChart, a ∈ chartFacets i →
      f ∈ Set.range (boundarySectionOnTorus R (liftCoordinates ⟨0, 0, -k⟩) i (chartFacets i) a)) ↔
      ∀ m ∈ f.coeff.support, boundaryResidueWeight k a ⟨m 0, m 1, m 2⟩ := by
  let d := liftCoordinates ⟨0, 0, -k⟩
  have hd (b : Fin 6) : d b = if b = 5 then -k else 0 := by
    fin_cases b <;> simp [d, liftCoordinates]
  have hOrder (b : Fin 6) (m : Character) :
      rayPairing b m + d b = (ray b).dot ⟨m 0, m 1, m 2⟩ - (if b = 5 then k else 0) := by
    change (ray b).dot ⟨m 0, m 1, m 2⟩ + d b = _
    rw [hd]
    by_cases hb : b = 5 <;> simp [hb, sub_eq_add_neg]
  constructor
  · intro h m hm
    obtain ⟨i, hi⟩ := exists_maximalChart_ray a
    have hAt (j : MaximalChart) (hj : a ∈ chartFacets j) :=
      (mem_range_boundarySectionOnTorus_iff R d (i := j) Finset.Subset.rfl hj f).mp (h j hj) m hm
    refine ⟨?_, ?_⟩
    · rw [← hOrder]
      exact (hAt i hi).1
    · intro b hb
      rw [boundaryRayStar] at hb
      obtain ⟨j, hmem, hj⟩ := Finset.mem_biUnion.mp hb
      rw [← hOrder]
      exact (hAt j (Finset.mem_filter.mp hmem).2).2 b hj
  · intro h i hi
    apply (mem_range_boundarySectionOnTorus_iff R d (i := i) Finset.Subset.rfl hi f).mpr
    intro m hm
    obtain ⟨hZero, hNonnegative⟩ := h m hm
    refine ⟨(hOrder a m).trans hZero, ?_⟩
    intro b hb
    rw [hOrder]
    exact hNonnegative b (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hb⟩)

/-- The resulting section model has only constant Laurent coefficients,
with positive twist degree permitting a coefficient only at the
exceptional boundary. -/
theorem boundaryLaurentSection_negH_support_iff (k : ℤ) (hk : 0 ≤ k) (a : Fin 6)
    (f : TorusRing R) :
    (∀ i : MaximalChart, a ∈ chartFacets i →
      f ∈ Set.range (boundarySectionOnTorus R (liftCoordinates ⟨0, 0, -k⟩) i (chartFacets i) a)) ↔
      ∀ m ∈ f.coeff.support, m = 0 ∧ (a = 0 ∨ k = 0) := by
  have hChar (m : Character) : (⟨m 0, m 1, m 2⟩ : Ray) = ⟨0, 0, 0⟩ ↔ m = 0 := by
    constructor
    · intro h
      funext j
      fin_cases j
      · exact congrArg Ray.x h
      · exact congrArg Ray.y h
      · exact congrArg Ray.z h
    · rintro rfl
      rfl
  simp only [boundaryLaurentSection_negH_iff, boundaryResidueWeight_iff k hk, hChar]

end Uniruledness.AbelianCover
