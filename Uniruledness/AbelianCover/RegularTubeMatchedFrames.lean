import Uniruledness.AbelianCover.HeightTubeFrameChange

/-! Use prescribed compatible transverse frames near
the two ends of a regular orbit tube. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {V E M : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev J := (Model ℝ).prod (Model V)

set_option maxHeartbeats 4300000 in
/-- Change the transverse coordinates in a regular height
tube so that they use two prescribed compatible frames near
its ends, keeping height and the central orbit fixed. -/
theorem exists_regular_tube_with_matched_frames
    (hDim : 1 < Module.finrank ℝ V) (f : M → ℝ)
    (C : OpenPartialHomeomorph (ℝ × V) M)
    (hC : ContMDiffOn (J (V := V)) (Model E) ∞ C C.source)
    (hCi : ContMDiffOn (Model E) (J (V := V)) ∞ C.symm C.target)
    (hHeight : ∀ z ∈ C.source, f (C z) = z.1)
    {K : Set ℝ} (hK : IsCompact K) (hCenter : K ×ˢ ({0} : Set V) ⊆ C.source)
    (A B : V ≃L[ℝ] V) (hOrientation : 0 < (A.symm.trans B).toLinearMap.det)
    {a b : ℝ} (hab : a < b) :
    ∃ (r : ℝ) (U : Set ℝ) (S : OpenPartialHomeomorph (ℝ × V) M),
      0 < r ∧ IsOpen U ∧ K ⊆ U ∧ S.source = U ×ˢ ball 0 r ∧
      ContMDiffOn (J (V := V)) (Model E) ∞ S S.source ∧
      ContMDiffOn (Model E) (J (V := V)) ∞ S.symm S.target ∧
      (∀ z ∈ S.source, f (S z) = z.1) ∧ (∀ t, S (t, 0) = C (t, 0)) ∧
      ∀ z, (z.1 ≤ a → S z = C (z.1, A z.2)) ∧ (b ≤ z.1 → S z = C (z.1, B z.2)) := by
  obtain ⟨L, hL, hInv, hL₀, hL₁⟩ := exists_smooth_transverse_frame_alignment hDim A B hOrientation
  let F (t : ℝ) := L ((t - a) / (b - a))
  have hF : ContDiff ℝ ∞ F := hL.comp ((contDiff_id.sub contDiff_const).div_const _)
  obtain ⟨ρ, W, T, hρ, _, hKW, hSrc, hT, hTi, hTF⟩ :=
    exists_height_tube_frame_change F hF hK (fun t _ => hInv _)
  let S₀ := T.trans C
  have hS₀ : ContMDiffOn (J (V := V)) (Model E) ∞ S₀ S₀.source :=
    hC.comp (hT.mono inter_subset_left) inter_subset_right
  have hS₀i : ContMDiffOn (Model E) (J (V := V)) ∞ S₀.symm S₀.target :=
    hTi.comp (hCi.mono inter_subset_left) inter_subset_right
  have hT₀ (t : ℝ) : T (t, 0) = (t, 0) := by simp [hTF]
  have hCenter₀ : K ×ˢ ({0} : Set V) ⊆ S₀.source := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    change v = 0 at hv
    subst v
    have hx : (t, (0 : V)) ∈ T.source := hSrc.symm ▸ ⟨hKW ht, mem_ball_self hρ⟩
    refine ⟨hx, ?_⟩
    change T (t, 0) ∈ C.source
    rw [hT₀]
    exact hCenter ⟨ht, mem_singleton _⟩
  obtain ⟨U, R, hU, hR, hKU, h₀R, hUR⟩ :=
    generalized_tube_lemma hK isCompact_singleton S₀.open_source hCenter₀
  obtain ⟨r, hr, hrR⟩ := Metric.mem_nhds_iff.mp (hR.mem_nhds (h₀R (mem_singleton (0 : V))))
  let O := U ×ˢ ball (0 : V) r
  let S := S₀.restrOpen O (hU.prod isOpen_ball)
  have hO : O ⊆ S₀.source := (prod_mono Subset.rfl hrR).trans hUR
  refine ⟨r, U, S, hr, hU, hKU, inter_eq_right.mpr hO,
    hS₀.mono inter_subset_left, hS₀i.mono inter_subset_left, ?_, ?_, ?_⟩
  · intro z hz
    change f (C (T z)) = z.1
    have hzC : T z ∈ C.source := hz.1.2
    rw [hHeight (T z) hzC, hTF]
  · intro t
    change C (T (t, 0)) = C (t, 0)
    rw [hT₀]
  · intro z
    have hEq : S z = C (z.1, F z.1 z.2) := by
      change C (T z) = _
      rw [hTF]
    rw [hEq]
    constructor
    · intro hz
      have hF₀ : F z.1 = A.toContinuousLinearMap :=
        hL₀ _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (sub_pos.mpr hab).le)
      rw [hF₀]
      rfl
    · intro hz
      have hF₁ : F z.1 = B.toContinuousLinearMap :=
        hL₁ _ ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith))
      rw [hF₁]
      rfl

end

end Uniruledness.AbelianCover
