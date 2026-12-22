import Uniruledness.AbelianCover.SeparableQuadraticHeightChart

/-! The positive radial half of an axis-split Morse chart
has smooth coordinates given by actual height and the
transverse vector. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {V D E M : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 3900000 in
/-- A height-preserving regular chart on one side of a
critical point, compatible with a separable Morse chart.
On the radial half-axis its transverse coordinate is zero. -/
theorem exists_morse_axis_regular_height_coordinates
    (f : M → ℝ) (c : OpenPartialHomeomorph M D)
    (hc : ContMDiffOn (Model E) (Model D) ∞ c c.source)
    (hci : ContMDiffOn (Model D) (Model E) ∞ c.symm c.target)
    (L : (ℝ × V) ≃L[ℝ] D)
    (Q : V → ℝ) (hQ : ContDiff ℝ ∞ Q) (a k : ℝ) (hk : k ≠ 0)
    (hHeight : ∀ z : ℝ × V, L z ∈ c.target → f (c.symm (L z)) = a + k * z.1 ^ 2 + Q z.2) :
    ∃ T : OpenPartialHomeomorph (ℝ × V) M,
      ContMDiffOn (Model (ℝ × V)) (Model E) ∞ T T.source ∧
      ContMDiffOn (Model E) (Model (ℝ × V)) ∞ T.symm T.target ∧
      (∀ z ∈ T.source, f (T z) = z.1) ∧
      (∀ t : ℝ, 0 < t → ∀ w : V, L (t, w) ∈ c.target →
        (a + k * t ^ 2 + Q w, w) ∈ T.source ∧
        T (a + k * t ^ 2 + Q w, w) = c.symm (L (t, w))) ∧
      ∀ z ∈ T.source, ∃ t > 0, L (t, z.2) ∈ c.target ∧
        z.1 = a + k * t ^ 2 + Q z.2 ∧ T z = c.symm (L (t, z.2)) := by
  let S := separableQuadraticHeightChart Q hQ.continuous a k hk
  let L' := L.toHomeomorph.toOpenPartialHomeomorph
  let T := S.symm.trans (L'.trans c.symm)
  obtain ⟨hS, hSi⟩ := separableQuadraticHeightChart_smooth Q hQ a k hk
  have hL : ContMDiff (Model (ℝ × V)) (Model D) ∞ L := L.toContinuousLinearMap.contDiff.contMDiff
  have hLi : ContMDiff (Model D) (Model (ℝ × V)) ∞ L.symm :=
    L.symm.toContinuousLinearMap.contDiff.contMDiff
  have hT : ContMDiffOn (Model (ℝ × V)) (Model E) ∞ T T.source := by
    have hG : ContMDiffOn (Model (ℝ × V)) (Model E) ∞ (L'.trans c.symm) (L'.trans c.symm).source :=
      hci.comp hL.contMDiffOn inter_subset_right
    exact hG.comp (hSi.contMDiffOn.mono inter_subset_left) inter_subset_right
  have hTi : ContMDiffOn (Model E) (Model (ℝ × V)) ∞ T.symm T.target := by
    have hG : ContMDiffOn (Model E) (Model (ℝ × V)) ∞
        (L'.trans c.symm).symm (L'.trans c.symm).target :=
      hLi.comp_contMDiffOn (hc.mono inter_subset_left)
    exact hS.contMDiffOn.comp (hG.mono inter_subset_left) inter_subset_right
  refine ⟨T, hT, hTi, ?_, ?_, ?_⟩
  · intro z hz
    have hzS : z ∈ S.target := hz.1
    have hzC : L (S.symm z) ∈ c.target := hz.2.2
    have hRight : (S (S.symm z)).1 = z.1 := congrArg (Prod.fst : ℝ × V → ℝ) (S.right_inv hzS)
    exact (hHeight _ hzC).trans hRight
  · intro t ht w hw
    have hz : (t, w) ∈ S.source := ⟨ht, mem_univ _⟩
    have hIn : S (t, w) ∈ T.source := by
      refine ⟨S.map_source hz, mem_univ _, ?_⟩
      change L (S.symm (S (t, w))) ∈ c.target
      rwa [S.left_inv hz]
    have hEq : T (S (t, w)) = c.symm (L (t, w)) := by
      change c.symm (L (S.symm (S (t, w)))) = _
      rw [S.left_inv hz]
    exact ⟨hIn, hEq⟩
  · intro z hz
    have hS₀ : z ∈ S.target := hz.1
    have hS₁ : S.symm z ∈ S.source := S.map_target hS₀
    have hEq₀ : (S.symm z).2 = z.2 := by
      change (S (S.symm z)).2 = z.2
      rw [S.right_inv hS₀]
    have hEq₁ : a + k * (S.symm z).1 ^ 2 + Q (S.symm z).2 = z.1 := by
      change (S (S.symm z)).1 = z.1
      rw [S.right_inv hS₀]
    have hR : S.symm z = ((S.symm z).1, z.2) := Prod.ext rfl hEq₀
    refine ⟨(S.symm z).1, hS₁.1, ?_, ?_, ?_⟩
    · exact hR ▸ (show L (S.symm z) ∈ c.target from hz.2.2)
    · rw [← hEq₀]
      exact hEq₁.symm
    · change c.symm (L (S.symm z)) = _
      rw [hR]

end

end Uniruledness.AbelianCover
