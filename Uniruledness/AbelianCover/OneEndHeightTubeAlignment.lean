import Uniruledness.AbelianCover.NormalizeHeightTubeTransition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Two regular height tubes along a common orbit can be
joined near a reference height after reparametrizing the
transverse coordinates of one tube. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {V E M : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev J := (Model ℝ).prod (Model V)

set_option maxHeartbeats 4800000 in
/-- Align a regular tube with a fixed end using any smooth
switch. A constant linear change of the central frame
accounts for the initial difference of transverse coordinates. -/
theorem exists_switchable_height_tube_alignment
    (f : M → ℝ) (C T : OpenPartialHomeomorph (ℝ × V) M)
    (hC : ContMDiffOn (J (V := V)) (Model E) ∞ C C.source)
    (hCi : ContMDiffOn (Model E) (J (V := V)) ∞ C.symm C.target)
    (hT : ContMDiffOn (J (V := V)) (Model E) ∞ T T.source)
    (hTi : ContMDiffOn (Model E) (J (V := V)) ∞ T.symm T.target)
    (hHeightC : ∀ z ∈ C.source, f (C z) = z.1)
    (hHeightT : ∀ z ∈ T.source, f (T z) = z.1)
    (t₀ : ℝ)
    (hCenter : ∀ᶠ t in 𝓝 t₀, (t, 0) ∈ C.source ∧ (t, 0) ∈ T.source ∧ C (t, 0) = T (t, 0)) :
    ∃ (A : V ≃L[ℝ] V) (δ : ℝ), 0 < δ ∧
      ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → (∀ t, α t ∈ Icc 0 1) →
      ∃ (r : ℝ) (U : Set ℝ) (S : OpenPartialHomeomorph (ℝ × V) M),
        0 < r ∧ IsOpen U ∧ Icc (t₀ - δ) (t₀ + δ) ⊆ U ∧ S.source = U ×ˢ ball 0 r ∧
        ContMDiffOn (J (V := V)) (Model E) ∞ S S.source ∧
        ContMDiffOn (Model E) (J (V := V)) ∞ S.symm S.target ∧
        (∀ z ∈ S.source, f (S z) = z.1) ∧
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), S (t, 0) = C (t, 0)) ∧
        ∀ z ∈ S.source, (α z.1 = 0 → S z = T z) ∧ (α z.1 = 1 → S z = C (z.1, A.symm z.2)) := by
  obtain ⟨hCenterC, hCenterT, hCenterEq⟩ := hCenter.self_of_nhds
  obtain ⟨C', A, hC'Src, hC', hC'i, hC'Eq, hHeightC', hNormal⟩ :=
    exists_normalized_height_tube_transition f C T hC hCi hT hTi hHeightC hHeightT
      t₀ hCenterC hCenterT hCenterEq
  have hC'Center : ∀ᶠ t in 𝓝 t₀, (t, 0) ∈ C'.source ∧ (t, 0) ∈ T.source ∧ C' (t, 0) = T (t, 0) := by
    filter_upwards [hCenter] with t ht
    refine ⟨?_, ht.2.1, ?_⟩
    · rw [hC'Src]
      change (t, A.symm 0) ∈ C.source
      simpa only [map_zero] using ht.1
    · rw [hC'Eq, map_zero]
      exact ht.2.2
  have hD := continuousAt_height_tube_chart_transition_normal_derivative C' T hC' hTi
    hC'Center.self_of_nhds.1 (by
      rw [hC'Center.self_of_nhds.2.2]
      exact T.map_source hCenterT)
  obtain ⟨δ, hδ, hInterp⟩ :=
    exists_near_identity_height_tube_interpolation f C' T hC' hC'i hT hTi
      hHeightC' hHeightT t₀ hC'Center hD hNormal
  refine ⟨A, δ, hδ, fun α hα hαRange => ?_⟩
  obtain ⟨r, U, S, hr, hU, hKU, hSrc, hS, hSi, hHeight, hMid, hEnds⟩ := hInterp α hα hαRange
  refine ⟨r, U, S, hr, hU, hKU, hSrc, hS, hSi, hHeight, ?_, ?_⟩
  · intro t ht
    rw [hMid t ht, hC'Eq, map_zero]
  · intro z hz
    exact ⟨(hEnds z hz).1, fun h => ((hEnds z hz).2 h).trans (hC'Eq z)⟩

set_option maxHeartbeats 4800000 in
/-- Align two regular tube charts near a reference height.
The resulting chart agrees with the fixed end below a
switching interval and with the linearly reparametrized
central tube above it. -/
theorem exists_one_end_height_tube_alignment
    (f : M → ℝ) (C T : OpenPartialHomeomorph (ℝ × V) M)
    (hC : ContMDiffOn (J (V := V)) (Model E) ∞ C C.source)
    (hCi : ContMDiffOn (Model E) (J (V := V)) ∞ C.symm C.target)
    (hT : ContMDiffOn (J (V := V)) (Model E) ∞ T T.source)
    (hTi : ContMDiffOn (Model E) (J (V := V)) ∞ T.symm T.target)
    (hHeightC : ∀ z ∈ C.source, f (C z) = z.1)
    (hHeightT : ∀ z ∈ T.source, f (T z) = z.1)
    (t₀ : ℝ)
    (hCenter : ∀ᶠ t in 𝓝 t₀, (t, 0) ∈ C.source ∧ (t, 0) ∈ T.source ∧ C (t, 0) = T (t, 0)) :
    ∃ (A : V ≃L[ℝ] V) (δ : ℝ), 0 < δ ∧
      ∀ l u : ℝ, l < u → ∃ (r : ℝ) (U : Set ℝ) (S : OpenPartialHomeomorph (ℝ × V) M),
        0 < r ∧ IsOpen U ∧ Icc (t₀ - δ) (t₀ + δ) ⊆ U ∧ S.source = U ×ˢ ball 0 r ∧
        ContMDiffOn (J (V := V)) (Model E) ∞ S S.source ∧
        ContMDiffOn (Model E) (J (V := V)) ∞ S.symm S.target ∧
        (∀ z ∈ S.source, f (S z) = z.1) ∧
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), S (t, 0) = C (t, 0)) ∧
        ∀ z ∈ S.source, (z.1 ≤ l → S z = T z) ∧ (u ≤ z.1 → S z = C (z.1, A.symm z.2)) := by
  obtain ⟨A, δ, hδ, hInterp⟩ :=
    exists_switchable_height_tube_alignment f C T hC hCi hT hTi hHeightC hHeightT t₀ hCenter
  refine ⟨A, δ, hδ, fun l u hlu => ?_⟩
  let α (t : ℝ) := Real.smoothTransition ((t - l) / (u - l))
  have hα : ContDiff ℝ ∞ α :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hαRange (t : ℝ) : α t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hα₀ (t : ℝ) (ht : t ≤ l) : α t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hlu).le)
  have hα₁ (t : ℝ) (ht : u ≤ t) : α t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hlu)).mpr (by linarith))
  obtain ⟨r, U, S, hr, hU, hKU, hSrc, hS, hSi, hHeight, hMid, hEnds⟩ := hInterp α hα hαRange
  refine ⟨r, U, S, hr, hU, hKU, hSrc, hS, hSi, hHeight, hMid, ?_⟩
  intro z hz
  exact ⟨fun hl => (hEnds z hz).1 (hα₀ _ hl), fun hu => (hEnds z hz).2 (hα₁ _ hu)⟩

end

end Uniruledness.AbelianCover
