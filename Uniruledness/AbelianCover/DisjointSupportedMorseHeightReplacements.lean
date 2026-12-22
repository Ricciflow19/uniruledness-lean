import Uniruledness.AbelianCover.ProperMorseShortenedConnectingBands

/-! Combine finitely many smooth height replacements with disjoint
compact supports. At every point the result agrees as a germ with
one of the replacements or with the original height. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ

variable {D M ι : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold (J D) ∞ M] [T2Space M] [Finite ι]

set_option maxHeartbeats 4500000 in
/-- Pointwise addition of disjointly supported changes keeps the exact
local germs and preserves properness on compact height intervals. -/
theorem exists_disjoint_supported_morse_height_replacements
    (f : M → ℝ) (hf : ContMDiff (J D) R ∞ f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (g : ι → M → ℝ) (hg : ∀ i, ContMDiff (J D) R ∞ (g i))
    (K : ι → Set M) (hK : ∀ i, IsCompact (K i))
    (hDisj : Pairwise (Disjoint on K)) (hOff : ∀ i, EqOn (g i) f (K i)ᶜ)
    (hCrit : ∀ i, {y | mfderiv (J D) R (g i) y = 0} = {y | mfderiv (J D) R f y = 0}) :
    ∃ F : M → ℝ, ContMDiff (J D) R ∞ F ∧ (∀ l u, IsCompact (F ⁻¹' Icc l u)) ∧
      (∀ i x, x ∈ K i → F =ᶠ[𝓝 x] g i) ∧
      (∀ x ∉ ⋃ i, K i, F =ᶠ[𝓝 x] f) ∧
      {y | mfderiv (J D) R F y = 0} = {y | mfderiv (J D) R f y = 0} := by
  classical
  letI := Fintype.ofFinite ι
  let F (x : M) := f x + ∑ i, (g i x - f x)
  let S := ⋃ i, K i
  have hS : IsCompact S := isCompact_iUnion hK
  have hEqOn (i : ι) (x : M) (hx : ∀ j, j ≠ i → x ∉ K j) : F x = g i x := by
    have hSum : (∑ j, (g j x - f x)) = g i x - f x := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        rw [hOff j (hx j hj), sub_self]
      · simp
    dsimp [F]
    rw [hSum]
    ring
  have hEqOff (x : M) (hx : x ∉ S) : F x = f x := by
    have hEach (i : ι) : g i x - f x = 0 := by
      rw [hOff i (fun h => hx (mem_iUnion.mpr ⟨i, h⟩)), sub_self]
    have hSum : (∑ i, (g i x - f x)) = 0 := by
      exact (Finset.sum_congr rfl (fun i _ => hEach i)).trans (by simp)
    change f x + (∑ i, (g i x - f x)) = f x
    rw [hSum, add_zero]
  have hLocal (i : ι) (x : M) (hx : x ∈ K i) : F =ᶠ[𝓝 x] g i := by
    let T := ⋃ j : {j : ι // j ≠ i}, K j.val
    have hT : IsCompact T := isCompact_iUnion fun j => hK j.val
    have hxT : x ∉ T := by
      rintro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact (disjoint_left.mp (hDisj j.property)) hj hx
    filter_upwards [hT.isClosed.isOpen_compl.eventually_mem hxT] with y hy
    exact hEqOn i y fun j hj h => hy (mem_iUnion.mpr ⟨⟨j, hj⟩, h⟩)
  have hLocalOff (x : M) (hx : x ∉ S) : F =ᶠ[𝓝 x] f :=
    (hS.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => hEqOff y hy
  have hF : ContMDiff (J D) R ∞ F := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact (hg i x).congr_of_eventuallyEq (hLocal i x hi)
    · exact (hf x).congr_of_eventuallyEq (hLocalOff x hx)
  have hCF (l u : ℝ) : IsCompact (F ⁻¹' Icc l u) := by
    apply (hS.union (hCompact l u)).of_isClosed_subset (isClosed_Icc.preimage hF.continuous)
    intro x hx
    by_cases h : x ∈ S
    · exact Or.inl h
    · exact Or.inr (show f x ∈ Icc l u from (hEqOff x h) ▸ hx)
  refine ⟨F, hF, hCF, hLocal, hLocalOff, ?_⟩
  ext x
  by_cases hx : x ∈ S
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    change mfderiv (J D) R F x = 0 ↔ mfderiv (J D) R f x = 0
    rw [mfderiv_toModel_eq_of_eventuallyEq (I := J D) (hLocal i x hi)]
    exact Set.ext_iff.mp (hCrit i) x
  · change mfderiv (J D) R F x = 0 ↔ mfderiv (J D) R f x = 0
    rw [mfderiv_toModel_eq_of_eventuallyEq (I := J D) (hLocalOff x hx)]
    rfl

end

end Uniruledness.AbelianCover
