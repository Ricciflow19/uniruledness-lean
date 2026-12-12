import Uniruledness.AbelianCover.NormalizationBoundaryIntersectionLength

/-!
# The pullback of every distinct triple of toric boundary divisors
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option backward.isDefEq.respectTransparency false in
/-- When the chosen boundary rays lie in no common cone, their
scheme-theoretic intersection remains empty after normalization pullback. -/
theorem hBranchNormalization_boundaryIntersection_isEmpty (A : Finset (Fin 6))
    (hA : ¬ ∃ i : MaximalChart, A ⊆ chartFacets i) :
    IsEmpty (↥(pullback (boundaryIntersectionInclusion K A) (toricKummerCoverMap K (hBranchRatio K)) : Scheme.{u})) := by
  let b := boundaryIntersectionInclusion K A
  let p := toricKummerCoverMap K (hBranchRatio K)
  refine ⟨fun z => ?_⟩
  let y := b (pullback.fst b p z)
  have hy : y ∈ Set.range b := ⟨pullback.fst b p z, rfl⟩
  rw [show b = boundaryIntersectionInclusion K A from rfl, boundaryIntersectionInclusion_range] at hy
  exact hA ((rayBoundary_intersection_nonempty_iff K A).mp ⟨y, hy⟩)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A distinct triple of boundary divisors has empty pullback if it is
not a maximal cone, and otherwise has the indicated affine fiber of
degree 27, including its scheme multiplicities. -/
theorem hBranchNormalization_boundaryTripleIntersection (A : Finset (Fin 6)) (hA : A.card = 3)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    let b := boundaryIntersectionInclusion K A
    let p := toricKummerCoverMap K (hBranchRatio K)
    (¬ ∃ i : MaximalChart, A = chartFacets i) ∧ IsEmpty (↥(pullback b p : Scheme.{u})) ∨
      ∃ i : MaximalChart, A = chartFacets i ∧
        let R := BranchAlgebra ((maximalChartOriginEvaluation K i).toRingHom ∘ hBranchChartSections K i)
        ∃ e : pullback b p ≅ Spec (CommRingCat.of R),
          e.inv ≫ pullback.fst b p ≫ b ≫ toricStructureMap K =
            Spec.map (CommRingCat.ofHom (algebraMap K R)) ∧ Module.finrank K R = 27 := by
  by_cases h : ∃ i : MaximalChart, A ⊆ chartFacets i
  · obtain ⟨i, hi⟩ := h
    have hEq : A = chartFacets i := Finset.eq_of_subset_of_card_le hi (by rw [hA, chartFacets_card])
    subst A
    exact Or.inr ⟨i, rfl, hBranchNormalization_maximalBoundaryIntersection_length K i hζ⟩
  · exact Or.inl ⟨fun ⟨i, hi⟩ => h ⟨i, hi.le⟩, hBranchNormalization_boundaryIntersection_isEmpty K A h⟩

end Uniruledness.AbelianCover
