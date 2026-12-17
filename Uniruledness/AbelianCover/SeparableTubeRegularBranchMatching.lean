import Uniruledness.AbelianCover.SingleInterfaceHeightTube
import Uniruledness.AbelianCover.SeparableHeightProfileCoordinates
import Uniruledness.AbelianCover.MorseEndpointParameterCoordinates

/-! Match an exterior regular height tube to a prescribed
separable chart on their common regular orbit branch. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D Z M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [TopologicalSpace M] [ChartedSpace D M] [T2Space M]

private abbrev Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)
private abbrev J := Model (ℝ × Z)
private abbrev Jp := (Model ℝ).prod (Model Z)

set_option maxHeartbeats 5400000 in
/-- A regular tube in height coordinates can be put in
separable coordinates with a prescribed transverse form,
matching an existing separable chart near their interface. -/
theorem exists_separable_height_tube_matching_regular_branch
    (f : M → ℝ) (G : OpenPartialHomeomorph ℝ ℝ)
    (hG : ContDiffOn ℝ ∞ G G.source) (hGi : ContDiffOn ℝ ∞ G.symm G.target)
    (Q : Z → ℝ) (hQ : ContDiff ℝ ∞ Q) (hQ₀ : Q 0 = 0)
    (C T : OpenPartialHomeomorph (ℝ × Z) M)
    (hC : ContMDiffOn (Jp (Z := Z)) (Model D) ∞ C C.source)
    (hCi : ContMDiffOn (Model D) (Jp (Z := Z)) ∞ C.symm C.target)
    (hT : ContMDiffOn (J (Z := Z)) (Model D) ∞ T T.source)
    (hTi : ContMDiffOn (Model D) (J (Z := Z)) ∞ T.symm T.target)
    (hHeightC : ∀ z ∈ C.source, f (C z) = z.1)
    (hHeightT : ∀ z ∈ T.source, f (T z) = G z.1 + Q z.2)
    {K : Set ℝ} (hK : IsCompact K) (hKG : K ⊆ G.source) {s₀ : ℝ} (hs₀ : s₀ ∈ interior K)
    (γ : ℝ → M) (hCC : ∀ s ∈ K, (G s, 0) ∈ C.source ∧ C (G s, 0) = γ s)
    (hTC : ∀ᶠ s in 𝓝 s₀, (s, (0 : Z)) ∈ T.source ∧ T (s, 0) = γ s) :
    ∃ S : OpenPartialHomeomorph (ℝ × Z) M,
      ContMDiffOn (J (Z := Z)) (Model D) ∞ S S.source ∧
      ContMDiffOn (Model D) (J (Z := Z)) ∞ S.symm S.target ∧
      (∀ z ∈ S.source, f (S z) = G z.1 + Q z.2) ∧
      (∀ s ∈ K, (s, 0) ∈ S.source ∧ S (s, 0) = γ s) ∧
      (S : ℝ × Z → M) =ᶠ[𝓝 (s₀, 0)] T := by
  obtain ⟨B, hBS, hB, hBi, hBEq, hHeightB⟩ :=
    exists_height_coordinates_of_separable_profile f T hT hTi G hG hGi Q hQ hHeightT
  have hAtG : s₀ ∈ G.source := hKG (interior_subset hs₀)
  have hNearK : ∀ᶠ s in 𝓝 s₀, s ∈ K :=
    (isOpen_interior.eventually_mem hs₀).mono (fun _ hs => interior_subset hs)
  have hNearS :
      ∀ᶠ s in 𝓝 s₀, (G s, (0 : Z)) ∈ C.source ∧ (G s, (0 : Z)) ∈ B.source ∧ C (G s, 0) = B (G s, 0) := by
    filter_upwards [hNearK, hTC] with s hs ht
    have hGAt := hKG hs
    have hBAt : (G s, (0 : Z)) ∈ B.source := by
      rw [hBS]
      simp only [mem_ofPred_eq, hQ₀, sub_zero, G.left_inv hGAt]
      exact ⟨G.map_source hGAt, ht.1⟩
    have hBAt' : B (G s, (0 : Z)) = T (s, 0) := by
      simpa only [hQ₀, add_zero] using
        height_coordinates_comp_profile T B G Q hBEq (z := (s, 0)) hGAt
    exact ⟨(hCC s hs).1, hBAt, (hCC s hs).2.trans (ht.2.symm.trans hBAt'.symm)⟩
  have hInv : Tendsto G.symm (𝓝 (G s₀)) (𝓝 s₀) := by
    have h := G.continuousOn_symm.continuousAt (G.open_target.mem_nhds (G.map_source hAtG))
    rwa [ContinuousAt, G.left_inv hAtG] at h
  have hNear :
      ∀ᶠ t in 𝓝 (G s₀), (t, (0 : Z)) ∈ C.source ∧ (t, 0) ∈ B.source ∧ C (t, 0) = B (t, 0) := by
    filter_upwards [hInv.eventually hNearS, G.open_target.eventually_mem (G.map_source hAtG)] with t ht hTarget
    rwa [G.right_inv hTarget] at ht
  have hKImage : IsCompact (G '' K) := hK.image_of_continuousOn (G.continuousOn.mono hKG)
  have hImageC (t : ℝ) (ht : t ∈ G '' K) : (t, (0 : Z)) ∈ C.source := by
    obtain ⟨s, hs, rfl⟩ := ht
    exact (hCC s hs).1
  have hB' := hB.comp contMDiff_height_product_to_normed_id.contMDiffOn (mapsTo_id _)
  have hBi' := contMDiff_height_normed_to_product_id.comp_contMDiffOn hBi
  obtain ⟨r, U, C', hr, _, hKU, hSrc, hC', hC'i, hProfile, hCenter, hNearB⟩ :=
    exists_regular_height_tube_matching_one_interface f C B hC hCi hB' hBi'
      hHeightC hHeightB hKImage hImageC ⟨s₀, interior_subset hs₀, rfl⟩ hNear
  have hC'N := hC'.comp contMDiff_height_normed_to_product_id.contMDiffOn (mapsTo_id _)
  have hC'Ni := contMDiff_height_product_to_normed_id.comp_contMDiffOn hC'i
  obtain ⟨S, hSS, hS, hSi, hSEq, hSHeight⟩ :=
    exists_separable_height_profile_coordinates f C' hC'N hC'Ni hProfile G hG hGi Q hQ
  refine ⟨S, hS, hSi, hSHeight, ?_, ?_⟩
  · intro s hs
    have hI : G s ∈ G '' K := ⟨s, hs, rfl⟩
    have hIn : (G s, (0 : Z)) ∈ C'.source := hSrc.symm ▸ ⟨hKU hI, mem_ball_self hr⟩
    refine ⟨?_, ?_⟩
    · rw [hSS]
      exact ⟨hKG hs, by simpa only [hQ₀, add_zero] using hIn⟩
    · rw [hSEq, hQ₀, add_zero, hCenter _ hI]
      exact (hCC s hs).2
  · let P (z : ℝ × Z) := (G z.1 + Q z.2, z.2)
    have hGAt := G.continuousOn.continuousAt (G.open_source.mem_nhds hAtG)
    have hP : ContinuousAt P (s₀, 0) :=
      ((hGAt.comp continuousAt_fst).add (hQ.continuous.continuousAt.comp continuousAt_snd)).prodMk continuousAt_snd
    have hP₀ : P (s₀, 0) = (G s₀, 0) := by simp [P, hQ₀]
    have he : Tendsto P (𝓝 (s₀, 0)) (𝓝 (G s₀, 0)) := hP₀ ▸ hP
    filter_upwards [he.eventually hNearB, continuousAt_fst.tendsto.eventually (G.open_source.eventually_mem hAtG)] with z hz hg
    exact (hSEq z).trans (hz.trans (height_coordinates_comp_profile T B G Q hBEq hg))

end

end Uniruledness.AbelianCover
