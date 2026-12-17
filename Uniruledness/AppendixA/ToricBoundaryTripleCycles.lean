import Uniruledness.AppendixA.ChowIntersections
import Uniruledness.AppendixA.ToricFixedPointDegree

/-!
# Triple intersections of distinct toric boundaries
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Limits

universe u

private theorem triple_subset_iff_eq (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∃ i : MaximalChart, ({a, b, c} : Finset (Fin 6)) ⊆ chartFacets i) ↔
      ∃ i : MaximalChart, chartFacets i = {a, b, c} := by
  constructor
  · rintro ⟨i, hi⟩
    have hCard : ({a, b, c} : Finset (Fin 6)).card = 3 := by
      simp [Finset.card_insert_of_notMem, hab, hac, hbc]
    exact ⟨i, (Finset.eq_of_subset_of_card_le hi (by rw [chartFacets_card, hCard])).symm⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [hi]

set_option maxRecDepth 8192 in
/-- The fan coefficient of a distinct boundary triple is one precisely on a maximal cone. -/
theorem chowDegree_boundaryTriple (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    chowDegree (chowClass (boundaryClass a) * chowClass (boundaryClass b) *
      chowClass (boundaryClass c)) =
        if ∃ i : MaximalChart, chartFacets i = ({a, b, c} : Finset (Fin 6)) then 1 else 0 := by
  rw [chowDegree_class_triple]
  revert hab hac hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

variable (K : Type u) [Field K]

local instance boundaryTriple_compact : CompactSpace (toricScheme K) := toricScheme_compactSpace K

/-- The reduced zero-cycle of a triple of distinct boundaries, supported on the corresponding
fixed point if their intersection is nonempty. -/
noncomputable def boundaryTripleCycle (a b c : Fin 6) : AlgebraicCycle (toricScheme K) ℤ :=
  if h : ∃ i : MaximalChart, chartFacets i = ({a, b, c} : Finset (Fin 6)) then
    toricFixedPointCycle K h.choose
  else 0

open Classical in
/-- The cycle of a distinct triple has coefficient one precisely on the intersection scheme. -/
theorem boundaryTripleCycle_apply (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : toricScheme K) :
    boundaryTripleCycle K a b c x =
      if x ∈ Set.range (boundaryIntersectionInclusion K {a, b, c}) then 1 else 0 := by
  by_cases h : ∃ i : MaximalChart, chartFacets i = ({a, b, c} : Finset (Fin 6))
  · have hRange : Set.range (boundaryIntersectionInclusion K {a, b, c}) =
        {toricFixedPoint K h.choose} := by
      calc
        _ = Set.range (boundaryIntersectionInclusion K (chartFacets h.choose)) :=
          congrArg (fun A => Set.range (boundaryIntersectionInclusion K A)) h.choose_spec.symm
        _ = _ := maximalBoundaryIntersection_range K h.choose
    rw [boundaryTripleCycle, dif_pos h, hRange]
    simp [toricFixedPointCycle, Function.locallyFinsuppWithin.single_apply]
  · have hx : x ∉ Set.range (boundaryIntersectionInclusion K {a, b, c}) := by
      rw [boundaryIntersectionInclusion_range]
      intro hx
      apply h
      apply (triple_subset_iff_eq a b c hab hac hbc).mp
      exact commonChart_of_boundaryPoint K x hx
    rw [boundaryTripleCycle, dif_neg h, if_neg hx]
    rfl

/-- Geometric fixed-point degrees recover the fan intersection numbers for distinct triples. -/
theorem boundaryTripleCycle_degree (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    AlgebraicCycle.degree (toricStructureMap K) (boundaryTripleCycle K a b c) =
      chowDegree (chowClass (boundaryClass a) * chowClass (boundaryClass b) *
        chowClass (boundaryClass c)) := by
  rw [chowDegree_boundaryTriple a b c hab hac hbc]
  unfold boundaryTripleCycle
  split_ifs with h
  · exact toricFixedPointCycle_degree K _
  · exact map_zero _

/-- The normalization triple consists of one rational fixed point and has geometric degree one. -/
theorem normalizationBoundaryTripleCycle_degree :
    AlgebraicCycle.degree (toricStructureMap K) (boundaryTripleCycle K 2 3 5) = 1 := by
  rw [boundaryTripleCycle_degree K 2 3 5 (by decide) (by decide) (by decide),
    chowBoundary_normalization, chowDegree_top]

end Uniruledness.AppendixA
