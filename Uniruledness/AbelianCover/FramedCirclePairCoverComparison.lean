import Uniruledness.AbelianCover.SequentialFramedCircleSurgeries
import Uniruledness.AbelianCover.CanonicalSmoothOpenOverlap
import Uniruledness.AbelianCover.SigmaManifoldAtlas

/-! The common exterior and the two exact annulus graphs determine
the pair surgery up to a diffeomorphism respecting all three pieces. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M Y Z : Type} [TopologicalSpace M] [TopologicalSpace Y] [TopologicalSpace Z]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]
  [ChartedSpace (Euc (n + 2)) Z]
  {A B : FramedInteriorCircleTube (J n) M (n + 1)} {a b : ℝ} {U : Opens M}

namespace FramedCirclePairSurgeryCover

private def capMap (S : FramedCirclePairSurgeryCover A B a b U Y) :
    (Σ _ : Bool, circleSurgeryCap n b) → Y
  | ⟨false, x⟩ => S.firstCap x
  | ⟨true, x⟩ => S.secondCap x

private theorem capMap_injective (S : FramedCirclePairSurgeryCover A B a b U Y) :
    Injective S.capMap := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  cases i <;> cases j
  · exact congrArg (Sigma.mk false) (S.firstCap_injective h)
  · exact (Set.disjoint_left.mp S.disjoint_caps (mem_range_self x)
      ⟨y, h.symm⟩).elim
  · exact (Set.disjoint_left.mp S.disjoint_caps (mem_range_self y) ⟨x, h⟩).elim
  · exact congrArg (Sigma.mk true) (S.secondCap_injective h)

private theorem capMap_range (S : FramedCirclePairSurgeryCover A B a b U Y) :
    range S.capMap = range S.firstCap ∪ range S.secondCap := by
  ext z
  constructor
  · rintro ⟨⟨i, x⟩, rfl⟩
    cases i
    · exact Or.inl (mem_range_self x)
    · exact Or.inr (mem_range_self x)
  · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨⟨false, x⟩, rfl⟩
    · exact ⟨⟨true, x⟩, rfl⟩

private theorem capMap_local (S : FramedCirclePairSurgeryCover A B a b U Y) :
    letI := circleSurgeryCapEuclideanChartedSpace n b
    letI : ChartedSpace (Euc (n + 2)) (Σ _ : Bool, circleSurgeryCap n b) := sigmaManifoldChartedSpace
    IsLocalDiffeomorph (J n) (J n) ∞ S.capMap := by
  let := circleSurgeryCapEuclideanChartedSpace n b
  let := circleSurgeryCap_isManifold n b
  exact sigmaManifold_isLocalDiffeomorph_of_pieces _ (by
    intro i
    cases i
    · exact S.firstCap_local
    · exact S.secondCap_local)

set_option maxHeartbeats 7500000 in
/-- A pair surgery comparison is fixed on the common exterior and
on each of the two original framed caps. -/
theorem exists_diffeomorph [IsManifold (J n) ∞ M] [Nonempty U] [Nonempty (circleSurgeryCap n b)]
    (S : FramedCirclePairSurgeryCover A B a b U Y)
    (T : FramedCirclePairSurgeryCover A B a b U Z) :
    ∃ D : Y ≃ₘ^∞⟮J n, J n⟯ Z,
      (∀ x, D (S.exterior x) = T.exterior x) ∧
      (∀ y, D (S.firstCap y) = T.firstCap y) ∧
      ∀ y, D (S.secondCap y) = T.secondCap y := by
  let K := circleSurgeryCap n b
  let := circleSurgeryCapEuclideanChartedSpace n b
  let := circleSurgeryCap_isManifold n b
  let := sigmaManifoldChartedSpace (E := Euc (n + 2)) (X := fun _ : Bool => K)
  let := sigmaManifold_isManifold (E := Euc (n + 2)) (X := fun _ : Bool => K)
  let : Nonempty (Σ _ : Bool, K) := ⟨⟨false, Classical.choice inferInstance⟩⟩
  have hCoverS (z : Y) : z ∈ range S.exterior ∪ range S.capMap := S.capMap_range.symm ▸ S.cover z
  have hCoverT (z : Z) : z ∈ range T.exterior ∪ range T.capMap := T.capMap_range.symm ▸ T.cover z
  have hRel (x : U) (z : Σ _ : Bool, K) : S.exterior x = S.capMap z ↔ T.exterior x = T.capMap z := by
    obtain ⟨i, y⟩ := z
    cases i
    · exact (S.first_overlap x y).trans (T.first_overlap x y).symm
    · exact (S.second_overlap x y).trans (T.second_overlap x y).symm
  obtain ⟨D, hExt, hCap⟩ := exists_diffeomorph_of_matching_local_diffeomorph_covers
    S.exterior S.capMap T.exterior T.capMap S.exterior_injective S.capMap_injective
    T.exterior_injective T.capMap_injective S.exterior_local S.capMap_local
    T.exterior_local T.capMap_local hCoverS hCoverT hRel
  exact ⟨D, hExt, fun y => hCap ⟨false, y⟩, fun y => hCap ⟨true, y⟩⟩

end FramedCirclePairSurgeryCover

end

end Uniruledness.AbelianCover
