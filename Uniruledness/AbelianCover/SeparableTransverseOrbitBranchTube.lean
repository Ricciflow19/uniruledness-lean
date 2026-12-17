import Uniruledness.AbelianCover.SeparableTubeRegularBranchMatching
import Uniruledness.AbelianCover.TransverseOrbitFlowChart

/-! Continue a separable chart along a compact regular
orbit branch whose heights may cross critical values. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D Z M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)
private abbrev R := Model ℝ
private abbrev J := Model (ℝ × Z)

set_option maxHeartbeats 6200000 in
/-- A compact regular branch of a given orbit has separable
height coordinates extending a prescribed chart germ. -/
theorem exists_separable_tube_along_transverse_orbit_branch
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞
      (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    (G : OpenPartialHomeomorph ℝ ℝ)
    (hG : ContDiffOn ℝ ∞ G G.source) (hGi : ContDiffOn ℝ ∞ G.symm G.target)
    (Q : Z → ℝ) (hQ : ContDiff ℝ ∞ Q) (hQ₀ : Q 0 = 0)
    (T : OpenPartialHomeomorph (ℝ × Z) M)
    (hT : ContMDiffOn (J (Z := Z)) (Model D) ∞ T T.source)
    (hTi : ContMDiffOn (Model D) (J (Z := Z)) ∞ T.symm T.target)
    (hHeightT : ∀ z ∈ T.source, f (T z) = G z.1 + Q z.2)
    {K : Set ℝ} (hK : IsCompact K) (hKG : K ⊆ G.source) {s₀ : ℝ} (hs₀ : s₀ ∈ interior K)
    (γ : ℝ → M) (x : M)
    (hOrbit : ∀ s ∈ K, ∃ t, γ s = Φ (x, t))
    (hLevel : ∀ s ∈ K, f (γ s) = G s)
    (hSlope : ∀ s ∈ K, (0 : ℝ) < mfderiv (Model D) R f (γ s) (W (γ s)))
    (hTC : ∀ᶠ s in 𝓝 s₀, (s, (0 : Z)) ∈ T.source ∧ T (s, 0) = γ s) :
    ∃ S : OpenPartialHomeomorph (ℝ × Z) M,
      ContMDiffOn (J (Z := Z)) (Model D) ∞ S S.source ∧
      ContMDiffOn (Model D) (J (Z := Z)) ∞ S.symm S.target ∧
      (∀ z ∈ S.source, f (S z) = G z.1 + Q z.2) ∧
      (∀ s ∈ K, (s, 0) ∈ S.source ∧ S (s, 0) = γ s) ∧
      (S : ℝ × Z → M) =ᶠ[𝓝 (s₀, 0)] T := by
  obtain ⟨B, hBS, hB, hBi, hBEq, hHeightB⟩ :=
    exists_height_coordinates_of_separable_profile f T hT hTi G hG hGi Q hQ hHeightT
  have hs₀K := interior_subset hs₀
  have hs₀G := hKG hs₀K
  obtain ⟨hs₀T, hT₀⟩ := hTC.self_of_nhds
  have hAtB : (G s₀, (0 : Z)) ∈ B.source := by
    rw [hBS]
    simp only [mem_ofPred_eq, hQ₀, sub_zero, G.left_inv hs₀G]
    exact ⟨G.map_source hs₀G, hs₀T⟩
  have hB₀ : B (G s₀, (0 : Z)) = γ s₀ := by
    have he := height_coordinates_comp_profile T B G Q hBEq (z := (s₀, 0)) hs₀G
    simpa only [hQ₀, add_zero, hT₀] using he
  obtain ⟨t₀, ht₀⟩ := hOrbit s₀ hs₀K
  let g (t : ℝ) := γ (G.symm t)
  have hKImage : IsCompact (G '' K) := hK.image_of_continuousOn (G.continuousOn.mono hKG)
  have hOrb (t : ℝ) (ht : t ∈ G '' K) : ∃ u, g t = Φ (B (G s₀, 0), u) := by
    obtain ⟨s, hs, rfl⟩ := ht
    obtain ⟨u, hu⟩ := hOrbit s hs
    refine ⟨u - t₀, ?_⟩
    change γ (G.symm (G s)) = Φ (B (G s₀, 0), u - t₀)
    rw [G.left_inv (hKG hs), hu, hB₀, ht₀, ← hAdd, show t₀ + (u - t₀) = u by ring]
  have hGL (t : ℝ) (ht : t ∈ G '' K) : f (g t) = t := by
    obtain ⟨s, hs, rfl⟩ := ht
    change f (γ (G.symm (G s))) = G s
    rw [G.left_inv (hKG hs), hLevel s hs]
  have hGS (t : ℝ) (ht : t ∈ G '' K) : (0 : ℝ) < mfderiv (Model D) R f (g t) (W (g t)) := by
    obtain ⟨s, hs, rfl⟩ := ht
    change (0 : ℝ) < mfderiv (Model D) R f (γ (G.symm (G s))) (W (γ (G.symm (G s))))
    rw [G.left_inv (hKG hs)]
    exact hSlope s hs
  have hB' := hB.comp contMDiff_height_product_to_normed_id.contMDiffOn (mapsTo_id _)
  have hBi' := contMDiff_height_normed_to_product_id.comp_contMDiffOn hBi
  obtain ⟨r, U, C, hr, _, hKU, hCS, hC, hCi, hHeightC, hCenter⟩ :=
    exists_centered_transverse_orbit_flow_tube f hf W hW Φ hΦ hZero hFlow hAdd hNonneg
      B hB' hBi' hHeightB hAtB (hB₀.symm ▸ hSlope s₀ hs₀K) hKImage g hOrb hGL hGS
  have hCC (s : ℝ) (hs : s ∈ K) : (G s, (0 : Z)) ∈ C.source ∧ C (G s, 0) = γ s := by
    have hs' : G s ∈ G '' K := ⟨s, hs, rfl⟩
    refine ⟨hCS.symm ▸ ⟨hKU hs', Metric.mem_ball_self hr⟩, ?_⟩
    rw [hCenter _ hs']
    change γ (G.symm (G s)) = γ s
    rw [G.left_inv (hKG hs)]
  exact exists_separable_height_tube_matching_regular_branch f G hG hGi Q hQ hQ₀
    C T hC hCi hT hTi hHeightC hHeightT hK hKG hs₀ γ hCC hTC

end

end Uniruledness.AbelianCover
