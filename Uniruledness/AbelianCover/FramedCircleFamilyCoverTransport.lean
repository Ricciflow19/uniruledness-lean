import Uniruledness.AbelianCover.FramedCircleFamilySurgeryCover
import Uniruledness.AbelianCover.FramedCircleTubeTransport

/-! The exact indexed cap cover is transported by diffeomorphisms
of the original and the final regular levels. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M M' Y Y' ι : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace M']
  [TopologicalSpace Y] [TopologicalSpace Y'] {n : ℕ} [ChartedSpace (Euc (n + 2)) M]
  [ChartedSpace (Euc (n + 2)) M'] [ChartedSpace (Euc (n + 2)) Y] [ChartedSpace (Euc (n + 2)) Y']

set_option maxHeartbeats 6000000 in
/-- Move both levels and every framed tube by their marked
identifications, preserving all the original cap parameters. -/
theorem exists_mapped_framed_circle_family_surgery_cover
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1))
    (A' : ι → FramedInteriorCircleTube (J n) M' (n + 1))
    (D : M' ≃ₘ^∞⟮J n, J n⟯ M) (E : Y ≃ₘ^∞⟮J n, J n⟯ Y')
    (hTube : ∀ i z, D ((A' i).tube z) = (A i).tube z)
    {a b : ℝ} (U : Opens M) (U' : Opens M')
    (hU : ∀ x, D x ∈ U ↔ x ∈ U') (S : FramedCircleFamilySurgeryCover A a b U Y) :
    ∃ T : FramedCircleFamilySurgeryCover A' a b U' Y',
      (∀ x : U', T.exterior x = E (S.exterior ⟨D x.val, (hU x.val).mpr x.property⟩)) ∧
      ∀ i y, T.cap i y = E (S.cap i y) := by
  let D₀ := diffeomorphRestrictOpens D U' U hU
  let f (x : U') := E (S.exterior (D₀ x))
  let cap (i : ι) (x : circleSurgeryCap n b) := E (S.cap i x)
  have hf : IsLocalDiffeomorph (J n) (J n) ∞ f := fun x =>
    (((D₀.isLocalDiffeomorph x).comp _ _ (S.exterior_local (D₀ x))).comp _ _ (E.isLocalDiffeomorph _))
  have hCap : letI := circleSurgeryCapEuclideanChartedSpace n b
      ∀ i, IsLocalDiffeomorph (J n) (J n) ∞ (cap i) := by
    let := circleSurgeryCapEuclideanChartedSpace n b
    intro i x
    exact (S.cap_local i x).comp _ _ (E.isLocalDiffeomorph _)
  refine ⟨⟨f, cap, E.injective.comp (S.exterior_injective.comp D₀.injective),
    fun i => E.injective.comp (S.cap_injective i), hf, hCap, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ => rfl⟩
  · intro i x y
    have hAnn : FramedCircleAnnulusRel (A i) a b (D x.val) y.val ↔
        FramedCircleAnnulusRel (A' i) a b x.val y.val := by
      constructor
      · rintro ⟨r, p, q, hr, hx, hy⟩
        exact ⟨r, p, q, hr, D.injective (hx.trans (hTube i _).symm), hy⟩
      · rintro ⟨r, p, q, hr, hx, hy⟩
        exact ⟨r, p, q, hr, (congrArg D hx).trans (hTube i _), hy⟩
    exact E.injective.eq_iff.trans ((S.overlap i (D₀ x) y).trans hAnn)
  · intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨x, rfl⟩ ⟨y, hy⟩
    exact disjoint_left.mp (S.disjoint_caps hij) (mem_range_self x) ⟨y, E.injective hy⟩
  · intro y
    obtain ⟨z, rfl⟩ := E.surjective y
    rcases S.cover z with ⟨x, rfl⟩ | hz
    · obtain ⟨x', rfl⟩ := D₀.surjective x
      exact Or.inl ⟨x', rfl⟩
    · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp hz
      exact Or.inr (mem_iUnion.mpr ⟨i, x, rfl⟩)

end

end Uniruledness.AbelianCover
