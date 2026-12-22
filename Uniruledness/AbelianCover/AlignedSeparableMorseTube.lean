import Uniruledness.AbelianCover.ThreeChartSeparableMorseTube
import Uniruledness.AbelianCover.SeparableHeightProfileCoordinates

/-! Turn an aligned regular height tube into the compact
orbit coordinates shared by the two endpoint charts. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E V D M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [T2Space M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev I := Model (ℝ × (E × V))
private abbrev Coord := ℝ × (E × V)

set_option maxHeartbeats 4200000 in
/-- After the regular height chart is aligned at two
interfaces, the longitudinal profile and transverse
quadratic form extend to one chart covering the entire
compact connecting orbit. -/
theorem exists_separable_morse_tube_from_aligned_height_chart
    (f : M → ℝ) (γ : ℝ → M) (hγ : InjOn γ (Icc 0 1))
    (H : OpenPartialHomeomorph ℝ ℝ) (hHS : H.source = Ioo 0 1)
    (hH : ContDiffOn ℝ ∞ H H.source) (hHi : ContDiffOn ℝ ∞ H.symm H.target)
    (T₀ C T₁ : OpenPartialHomeomorph (Coord (E := E) (V := V)) M)
    (hT₀ : ContMDiffOn (I (E := E) (V := V)) (Model D) ∞ T₀ T₀.source)
    (hTi₀ : ContMDiffOn (Model D) (I (E := E) (V := V)) ∞ T₀.symm T₀.target)
    (hC : ContMDiffOn (I (E := E) (V := V)) (Model D) ∞ C C.source)
    (hCi : ContMDiffOn (Model D) (I (E := E) (V := V)) ∞ C.symm C.target)
    (hT₁ : ContMDiffOn (I (E := E) (V := V)) (Model D) ∞ T₁ T₁.source)
    (hTi₁ : ContMDiffOn (Model D) (I (E := E) (V := V)) ∞ T₁.symm T₁.target)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hK₀ : ∀ t ∈ Icc 0 a, (t, 0) ∈ T₀.source ∧ T₀ (t, 0) = γ t)
    (hKC : ∀ t ∈ Icc a b, (H t, 0) ∈ C.source ∧ C (H t, 0) = γ t)
    (hK₁ : ∀ t ∈ Icc b 1, (t, 0) ∈ T₁.source ∧ T₁ (t, 0) = γ t)
    (hNear₀ : (fun z : Coord (E := E) (V := V) => C (H z.1 + quadraticMorseFunction z.2, z.2))
      =ᶠ[𝓝 (a, 0)] T₀)
    (hNear₁ : (fun z : Coord (E := E) (V := V) => C (H z.1 + quadraticMorseFunction z.2, z.2))
      =ᶠ[𝓝 (b, 0)] T₁)
    (hQ₀ : ∀ z ∈ T₀.source, f (T₀ z) = H z.1 + quadraticMorseFunction z.2)
    (hHC : ∀ z ∈ C.source, f (C z) = z.1)
    (hQ₁ : ∀ z ∈ T₁.source, f (T₁ z) = H z.1 + quadraticMorseFunction z.2) :
    ∃ (r : ℝ) (U : Set ℝ) (S : OpenPartialHomeomorph (Coord (E := E) (V := V)) M),
      0 < r ∧ IsOpen U ∧ Icc 0 1 ⊆ U ∧ S.source = U ×ˢ ball 0 r ∧
      ContMDiffOn (I (E := E) (V := V)) (Model D) ∞ S S.source ∧
      ContMDiffOn (Model D) (I (E := E) (V := V)) ∞ S.symm S.target ∧
      (∀ t ∈ Icc (0 : ℝ) 1, S (t, 0) = γ t) ∧
      (∀ z ∈ S.source, f (S z) = H z.1 + quadraticMorseFunction z.2) ∧
      ((S : Coord (E := E) (V := V) → M) =ᶠ[𝓝 ((0 : ℝ), 0)] T₀) ∧
      ((S : Coord (E := E) (V := V) → M) =ᶠ[𝓝 ((1 : ℝ), 0)] T₁) := by
  have hQ : ContDiff ℝ ∞ (quadraticMorseFunction (E := E) (V := V)) :=
    (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)
  obtain ⟨C', hC'S, hC', hC'i, hC'Eq, hC'Height⟩ :=
    exists_separable_height_profile_coordinates f C hC hCi hHC H hH hHi quadraticMorseFunction hQ
  have hKC' (t : ℝ) (ht : t ∈ Icc a b) : (t, 0) ∈ C'.source ∧ C' (t, 0) = γ t := by
    have htH : t ∈ H.source := by
      rw [hHS]
      exact ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
    refine ⟨?_, ?_⟩
    · rw [hC'S]
      exact ⟨htH, by simpa [quadraticMorseFunction] using (hKC t ht).1⟩
    · rw [hC'Eq]
      simpa [quadraticMorseFunction] using (hKC t ht).2
  have hNear₀' : (C' : Coord (E := E) (V := V) → M) =ᶠ[𝓝 (a, 0)] T₀ :=
    hNear₀.mono fun z hz => (hC'Eq z).trans hz
  have hNear₁' : (C' : Coord (E := E) (V := V) → M) =ᶠ[𝓝 (b, 0)] T₁ :=
    hNear₁.mono fun z hz => (hC'Eq z).trans hz
  exact exists_three_chart_separable_morse_tube f H γ hγ T₀ C' T₁ hT₀ hTi₀ hC' hC'i hT₁ hTi₁
    ha hab hb hK₀ hKC' hK₁ hNear₀' hNear₁' hQ₀ hC'Height hQ₁

end

end Uniruledness.AbelianCover
