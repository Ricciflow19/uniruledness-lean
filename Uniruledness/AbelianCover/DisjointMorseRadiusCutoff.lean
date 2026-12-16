import Uniruledness.AbelianCover.MorseRadiusCutoff

/-! A common smooth radius describes the exterior of a finite family
of disjoint Morse charts. It agrees with each chart's squared radius
near its own core. -/

namespace Uniruledness.AbelianCover

open Function Metric Set
open scoped ContDiff Manifold BigOperators

noncomputable section

variable {ι E F H M : Type*} [Finite ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev J (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

/-- A common radial cutoff has the exact radial coordinate at each
core. Every point below the outer radial cutoff belongs to its
unique local chart. -/
theorem exists_smoothMorseRadiusCutoff_of_disjoint_charts
    (e : ι → OpenPartialHomeomorph M (F × H))
    (he : ∀ i, ContMDiffOn (J E) (J (F × H)) ∞ (e i) (e i).source)
    (hDisj : Pairwise fun i j => Disjoint (e i).source (e j).source)
    {r R : ℝ} (hr : 0 < r) (hR : R < r ^ 2) (hChart : ∀ i, ball (0 : F × H) r ⊆ (e i).target) :
    ∃ ρ : M → ℝ, ContMDiff (J E) (J ℝ) ∞ ρ ∧
      (∀ i x, x ∈ (e i).source → quadraticMorseSquaredRadius (e i x) ≤ R →
        ρ x = quadraticMorseSquaredRadius (e i x)) ∧
      (∀ x, ρ x < R → ∃ i, x ∈ (e i).source ∧ ρ x = quadraticMorseSquaredRadius (e i x)) ∧
      ∀ i x, x ∈ (e i).source → ρ x < R → ρ x = quadraticMorseSquaredRadius (e i x) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose σ hσ hExact hBelow hOff using fun i =>
    exists_smoothMorseRadiusCutoff_constant_outside (e i) (he i) hr hR (hChart i)
  let ρ (x : M) := R + ∑ i, (σ i x - R)
  have hSum (s : Finset ι) : ContMDiff (J E) (J ℝ) ∞ (fun x => ∑ i ∈ s, (σ i x - R)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contMDiff_const (c := (0 : ℝ)))
    | @insert i s hi ih =>
      have he : (fun x : M => ∑ j ∈ insert i s, (σ j x - R)) =
          (fun x => σ i x - R) + (fun x => ∑ j ∈ s, (σ j x - R)) := by
        funext x
        exact Finset.sum_insert hi
      rw [he]
      exact ((hσ i).sub contMDiff_const).add ih
  have hSmooth : ContMDiff (J E) (J ℝ) ∞ ρ := contMDiff_const.add (hSum Finset.univ)
  have hOn (i : ι) (x : M) (hx : x ∈ (e i).source) : ρ x = σ i x := by
    dsimp [ρ]
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ hj
      have h := Set.disjoint_left.mp (hDisj (Ne.symm hj)) hx
      rw [hOff j h, sub_self]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  refine ⟨ρ, hSmooth, fun i x hx h => (hOn i x hx).trans (hExact i x hx h), ?_, ?_⟩
  · intro x hx
    by_contra! h
    have hOut (i : ι) : x ∉ (e i).source := by
      intro hIn
      have h₁ : σ i x < R := (hOn i x hIn) ▸ hx
      exact h i hIn ((hOn i x hIn).trans (hBelow i x h₁).2)
    have hVal : ρ x = R := by
      simp only [ρ, fun i => hOff i (hOut i), sub_self, Finset.sum_const_zero, add_zero]
    exact hx.ne hVal
  · intro i x hx h
    exact (hOn i x hx).trans (hBelow i x ((hOn i x hx) ▸ h)).2

end

end Uniruledness.AbelianCover
