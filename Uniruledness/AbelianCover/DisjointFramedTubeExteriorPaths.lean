import Uniruledness.AbelianCover.FramedTubeExteriorPaths

/-! Ambient path classes between exterior points have representatives
outside finitely many disjoint framed tubes. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set
open scoped Topology unitInterval

noncomputable section

universe u

variable {E V W : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace W]

/-- Represent any ambient path class in the common exterior.
The homotopy fixes every parameter whose original image is
outside the larger tubes. -/
theorem disjoint_framed_tubes_path_homotopy_to_exterior
    {ι : Type*} (S : Finset ι)
    (tube : ι → OpenPartialHomeomorph (sphere (0 : E) 1 × V) W)
    (a b r : ι → ℝ) (ρ : ι → W → ℝ)
    (ha : ∀ i ∈ S, 0 < a i) (hab : ∀ i ∈ S, a i < b i) (hbr : ∀ i ∈ S, b i < r i)
    (hTube : ∀ i ∈ S, (tube i).source = univ ×ˢ ball (0 : V) (r i))
    (hρ : ∀ i ∈ S, Continuous (ρ i))
    (hRadius : ∀ i ∈ S, ∀ p v, ‖v‖ ≤ b i → ρ i (tube i (p, v)) = ‖v‖)
    (hBelow : ∀ i ∈ S, ρ i ⁻¹' Iio (b i) = tube i '' (univ ×ˢ ball (0 : V) (b i)))
    (hDisj : (S : Set ι).PairwiseDisjoint (fun i => ρ i ⁻¹' Iio (b i)))
    (hDim : 1 < finrank ℝ V) {x y : W} (p : Path x y)
    (hx : ∀ i ∈ S, a i < ρ i x) (hy : ∀ i ∈ S, a i < ρ i y) :
    ∃ q : Path x y, ∃ H : p.Homotopy q,
      (∀ i ∈ S, ∀ s, a i < ρ i (q s)) ∧
      ∀ t s, (∀ i ∈ S, b i ≤ ρ i (p s)) → H (t, s) = p s := by
  classical
  suffices aux : ∀ (T : Finset ι), T ⊆ S →
      ∃ q : Path x y, ∃ H : p.Homotopy q,
        (∀ i ∈ T, ∀ s, a i < ρ i (q s)) ∧
        ∀ t s, (∀ i ∈ T, b i ≤ ρ i (p s)) → H (t, s) = p s by
    exact aux S (Finset.Subset.refl S)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ => ⟨p, ContinuousMap.HomotopyRel.refl _ _, by simp, fun _ _ _ => rfl⟩
  | @insert i T hiT IH =>
    intro hTS
    have hiS : i ∈ S := hTS (Finset.mem_insert_self i T)
    have hT : T ⊆ S := fun j hj => hTS (Finset.mem_insert_of_mem hj)
    obtain ⟨q, H, hQ, hHFix⟩ := IH hT
    obtain ⟨v, K, hV, hKFix, hKStay⟩ := framedTube_path_homotopy_to_exterior (tube i)
      (ha i hiS) (hab i hiS) (hbr i hiS) (hTube i hiS) (ρ i) (hρ i hiS)
      (hRadius i hiS) (hBelow i hiS) hDim q (hx i hiS) (hy i hiS)
    have hProtect (j : ι) (hj : j ∈ T) (s : I) : a j < ρ j (v s) := by
      by_cases hs : ρ i (q s) < b i
      · have hv : v s ∈ ρ i ⁻¹' Iio (b i) := (K.apply_one s) ▸ hKStay 1 s hs
        have hij : i ≠ j := fun h => hiT (h.symm ▸ hj)
        have hd := hDisj hiS (hT hj) hij
        have hvj : b j ≤ ρ j (v s) := not_lt.mp (Set.disjoint_left.mp hd hv)
        exact (hab j (hT hj)).trans_le hvj
      · have hv : v s = q s := (K.apply_one s).symm.trans (hKFix 1 s (not_lt.mp hs))
        rw [hv]
        exact hQ j hj s
    refine ⟨v, ContinuousMap.HomotopyRel.trans H K, ?_, ?_⟩
    · intro j hj s
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hV s
      · exact hProtect j hj s
    · intro t s hs
      have hpq : q s = p s := (H.apply_one s).symm.trans
        (hHFix 1 s (fun j hj => hs j (Finset.mem_insert_of_mem hj)))
      change (ContinuousMap.HomotopyRel.trans H K) (t, s) = p s
      rw [ContinuousMap.HomotopyRel.trans_apply]
      split
      · exact hHFix _ s (fun j hj => hs j (Finset.mem_insert_of_mem hj))
      · exact (hKFix _ s (hpq.symm ▸ hs i (Finset.mem_insert_self i T))).trans hpq

end

end Uniruledness.AbelianCover
