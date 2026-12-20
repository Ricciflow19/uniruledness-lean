import Uniruledness.AbelianCover.MorseWidthWingReparametrization

/-! The two wide radial wings glue across the common regular chart.
Preservation of the limiting slices excludes accidental identifications. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

variable {E V D M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [T2Space M] [ChartedSpace D M]

set_option maxHeartbeats 16000000 in
/-- Full positive and negative width cores whose limiting slices meet
in one point on the common height admit one separable Morse chart.
The compactly supported ambient alignments preserve the two endpoints. -/
theorem exists_separable_morse_width_chart_from_wings
    (f : M → ℝ) (h : ℝ → ℝ) (hh : Continuous h) {l c u m : ℝ}
    (hl : l < 0) (hc₀ : 0 < c) (hc₁ : c < 1) (hu : 1 < u) (hc : h c = m)
    (hLow : ∀ s ∈ Icc l c, h s ≤ m) (hHigh : ∀ s ∈ Icc c u, m ≤ h s)
    (P Q B₀ B₁ C : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hSmooth : ∀ T ∈ ({P, Q, B₀, B₁, C} : Set (OpenPartialHomeomorph (ℝ × (E × V)) M)),
      ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ T T.source ∧
      ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ T.symm T.target)
    (hPH : ∀ z ∈ P.source, f (P z) = h z.1 + quadraticMorseFunction z.2)
    (hQH : ∀ z ∈ Q.source, f (Q z) = h z.1 + quadraticMorseFunction z.2)
    (hBH : ∀ T ∈ ({B₀, B₁, C} : Set (OpenPartialHomeomorph (ℝ × (E × V)) M)),
      ∀ z ∈ T.source, f (T z) = z.1)
    (hPS : morseHeightWidthRegion h m 0 l c ⊆ P.source)
    (hQS : morseHeightWidthRegion h m 0 c u ⊆ Q.source)
    (hBridge₀ : ∀ᶠ z : ℝ × (E × V) in 𝓝 (c, 0),
      B₀ (h z.1 + quadraticMorseFunction z.2, z.2) = P z)
    (hBridge₁ : ∀ᶠ z : ℝ × (E × V) in 𝓝 (c, 0),
      B₁ (h z.1 + quadraticMorseFunction z.2, z.2) = Q z)
    (hAxis₀ : ∀ᶠ t in 𝓝 m, (t, 0) ∈ B₀.source ∧ (t, 0) ∈ C.source ∧ B₀ (t, 0) = C (t, 0))
    (hAxis₁ : ∀ᶠ t in 𝓝 m, (t, 0) ∈ B₁.source ∧ (t, 0) ∈ C.source ∧ B₁ (t, 0) = C (t, 0))
    (Back Forward : M → Prop)
    (hCB : ∀ z ∈ C.source, Back (C z) ↔ z.2.1 = 0)
    (hCF : ∀ z ∈ C.source, Forward (C z) ↔ z.2.2 = 0)
    (hB₀Limit : ∀ z ∈ B₀.source, z.2.1 = 0 → Back (B₀ z))
    (hB₁Limit : ∀ z ∈ B₁.source, z.2.2 = 0 → Forward (B₁ z))
    (hPLimit : ∀ z ∈ morseHeightWidthRegion h m 0 l c, Back (P z))
    (hQLimit : ∀ z ∈ morseHeightWidthRegion h m 0 c u, Forward (Q z))
    (p q x : M) (hp : P (0, 0) = p) (hq : Q (1, 0) = q) (hx : C (m, 0) = x)
    (hpOut : p ∉ C.target) (hqOut : q ∉ C.target)
    (hUnique : ∀ y, f y = m → Back y → Forward y → y = x) :
    ∃ S : OpenPartialHomeomorph (ℝ × (E × V)) M,
      ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ S S.source ∧
      ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ S.symm S.target ∧
      (∀ z ∈ S.source, f (S z) = h z.1 + quadraticMorseFunction z.2) ∧
      S (0, 0) = p ∧ S (1, 0) = q ∧
      ∃ ε > 0, ∃ δ > 0, morseHeightWidthRegion h m ε (l - δ) (u + δ) ⊆ S.source := by
  have hPC := hSmooth P (by simp)
  have hQC := hSmooth Q (by simp)
  have hB₀C := hSmooth B₀ (by simp)
  have hB₁C := hSmooth B₁ (by simp)
  have hCC := hSmooth C (by simp)
  have hmC := hAxis₀.self_of_nhds.2.1
  have hPlane₀ : ∀ᶠ z : ℝ × (E × V) in 𝓝 (m, 0),
      z.2.1 = 0 → (C.symm (B₀ z)).2.1 = 0 := by
    obtain ⟨hB, hC', he⟩ := hAxis₀.self_of_nhds
    have hTarget : B₀ (m, 0) ∈ C.target := by rw [he]; exact C.map_source hC'
    filter_upwards [B₀.open_source.eventually_mem hB,
      (hB₀C.1.contMDiffAt (B₀.open_source.mem_nhds hB)).continuousAt.eventually
        (C.open_target.eventually_mem hTarget)] with z hz hzt h
    exact (hCB _ (C.map_target hzt)).mp (by rw [C.right_inv hzt]; exact hB₀Limit z hz h)
  have hPlane₁ : ∀ᶠ z : ℝ × (E × V) in 𝓝 (m, 0),
      z.2.2 = 0 → (C.symm (B₁ z)).2.2 = 0 := by
    obtain ⟨hB, hC', he⟩ := hAxis₁.self_of_nhds
    have hTarget : B₁ (m, 0) ∈ C.target := by rw [he]; exact C.map_source hC'
    filter_upwards [B₁.open_source.eventually_mem hB,
      (hB₁C.1.contMDiffAt (B₁.open_source.mem_nhds hB)).continuousAt.eventually
        (C.open_target.eventually_mem hTarget)] with z hz hzt h
    exact (hCF _ (C.map_target hzt)).mp (by rw [C.right_inv hzt]; exact hB₁Limit z hz h)
  obtain ⟨R₀, R₁, Ψ, hΨs, hΨt, hΨ, hΨi, hΨH, hΨOff, _, hΨMap, hΨEq⟩ :=
    exists_ambient_alignment_of_regular_height_charts_preserving_vertical_plane f B₀ C
      hB₀C.1 hB₀C.2 hCC.1 hCC.2 (hBH B₀ (by simp)) (hBH C (by simp)) m hAxis₀ hPlane₀
  obtain ⟨U₀, U₁, Ω, hΩs, hΩt, hΩ, hΩi, hΩH, hΩOff, _, hΩMap, hΩEq⟩ :=
    exists_ambient_alignment_of_regular_height_charts_preserving_horizontal_plane f B₁ C
      hB₁C.1 hB₁C.2 hCC.1 hCC.2 (hBH B₁ (by simp)) (hBH C (by simp)) m hAxis₁ hPlane₁
  have hPres₀ (y : M) (hy : Back y) : Back (Ψ y) := by
    by_cases h : y ∈ C.target
    · let z := C.symm y
      have hz := C.map_target h
      have he : C z = y := C.right_inv h
      have hBack : z.2.1 = 0 := (hCB z hz).mp (he.symm ▸ hy)
      obtain ⟨hTarget, hPlane⟩ := hΨMap z hz
      have h := (hCB _ (C.map_target hTarget)).mpr (hPlane.mpr hBack)
      rw [C.right_inv hTarget, he] at h
      exact h
    · rwa [hΨOff h]
  have hPres₁ (y : M) (hy : Forward y) : Forward (Ω y) := by
    by_cases h : y ∈ C.target
    · let z := C.symm y
      have hz := C.map_target h
      have he : C z = y := C.right_inv h
      have hForward : z.2.2 = 0 := (hCF z hz).mp (he.symm ▸ hy)
      obtain ⟨hTarget, hPlane⟩ := hΩMap z hz
      have h := (hCF _ (C.map_target hTarget)).mpr (hPlane.mpr hForward)
      rw [C.right_inv hTarget, he] at h
      exact h
    · rwa [hΩOff h]
  obtain ⟨P', hP', hP'i, hP'S, hP'H, hP'Eq, hP'Core, hP'Germ⟩ :=
    exists_reparametrized_morse_width_wing f h hh hc P B₀ C hPC.1 hPC.2 hPH hPS hBridge₀
      R₀ R₁ Ψ hΨs hΨt hΨ hΨi hΨH hΨEq
  obtain ⟨Q', hQ', hQ'i, hQ'S, hQ'H, hQ'Eq, hQ'Core, hQ'Germ⟩ :=
    exists_reparametrized_morse_width_wing f h hh hc Q B₁ C hQC.1 hQC.2 hQH hQS hBridge₁
      U₀ U₁ Ω hΩs hΩt hΩ hΩi hΩH hΩEq
  have hP'x : P' (c, 0) = x := by
    have he := hP'Germ.eq_of_nhds
    simpa [hc, quadraticMorseFunction, hx] using he
  have hMeet (z w : ℝ × (E × V)) (hz : z ∈ morseHeightWidthRegion h m 0 l c)
      (hw : w ∈ morseHeightWidthRegion h m 0 c u) (hHeight : f (P' z) = m) (he : P' z = Q' w) :
      P' z = P' (c, 0) := by
    have hP'Limit : Back (P' z) := (hP'Eq z).symm ▸ hPres₀ _ (hPLimit _ (hP'Core z hz))
    have hQ'Limit : Forward (Q' w) := (hQ'Eq w).symm ▸ hPres₁ _ (hQLimit _ (hQ'Core w hw))
    exact (hUnique _ hHeight hP'Limit (he.symm ▸ hQ'Limit)).trans hP'x.symm
  obtain ⟨T, hT, hTi, hTH, hTP, hTQ, hWidths⟩ :=
    exists_glued_morse_chart_of_matching_height_width_cores f h hh
      (hl.trans hc₀).le (hc₁.trans hu).le hc hLow hHigh P' Q' hP' hP'i hQ' hQ'i
      hP'H hQ'H hP'S hQ'S (hP'Germ.trans hQ'Germ.symm) hMeet
  have hAtP : (0, (0 : E × V)) ∈ morseHeightWidthRegion h m 0 l c :=
    ⟨⟨hl.le, hc₀.le⟩, mem_closedBall_self (Real.sqrt_nonneg _), mem_closedBall_self (Real.sqrt_nonneg _)⟩
  have hAtQ : (1, (0 : E × V)) ∈ morseHeightWidthRegion h m 0 c u :=
    ⟨⟨hc₁.le, hu.le⟩, mem_closedBall_self (Real.sqrt_nonneg _), mem_closedBall_self (Real.sqrt_nonneg _)⟩
  refine ⟨T, hT, hTi, hTH, ?_, ?_, hWidths⟩
  · rw [hTP _ hAtP, hP'Eq]
    change Ψ (P (0, (R₀ 0, R₁ 0))) = p
    rw [R₀.map_zero, R₁.map_zero]
    change Ψ (P (0, (0 : E × V))) = p
    rw [hp, hΨOff hpOut]; rfl
  · rw [hTQ _ hAtQ, hQ'Eq]
    change Ω (Q (1, (U₀ 0, U₁ 0))) = q
    rw [U₀.map_zero, U₁.map_zero]
    change Ω (Q (1, (0 : E × V))) = q
    rw [hq, hΩOff hqOut]; rfl

end

end Uniruledness.AbelianCover
