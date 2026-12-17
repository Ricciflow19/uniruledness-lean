import Uniruledness.AbelianCover.MorseCriticalValueLoweringThroughRegularBand
import Uniruledness.AbelianCover.CompactHeightSectionCrossing

/-! Lowering a Morse critical value through a regular band
preserves the connecting orbits and their transverse sections. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D M E V : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M] [SigmaCompactSpace M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

/-- The set of points on a particular height section
with specified backward and forward orbit limits. -/
def HeightSectionConnections (f : M → ℝ) (b : ℝ) (Φ : M × ℝ → M) (p q : M) : Set M :=
  {x | f x = b ∧ Tendsto (fun t => Φ (x, t)) atBot (𝓝 p) ∧
    Tendsto (fun t => Φ (x, t)) atTop (𝓝 q)}

/-- A change of section along one flow identifies the
connecting orbits with fixed backward and forward limits. -/
theorem image_heightSectionConnections_of_flow_transport
    (f g : M → ℝ) (b c : ℝ) (Φ : M × ℝ → M)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (S : OpenPartialHomeomorph M M)
    (hSrc : f ⁻¹' {b} ⊆ S.source) (hTgt : g ⁻¹' {c} ⊆ S.target)
    (hSF : ∀ y ∈ S.source, g (S y) - c = f y - b ∧ ∃ t, S y = Φ (y, t))
    (p q : M) :
    S '' HeightSectionConnections f b Φ p q = HeightSectionConnections g c Φ p q := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨he, t, ht⟩ := hSF x (hSrc hx.1)
    refine ⟨by linarith [hx.1], ?_, ?_⟩
    · rw [ht]
      exact (tendsto_atBot_orbit_time_shift_iff Φ hZero hAdd x p t).2 hx.2.1
    · rw [ht]
      exact (tendsto_atTop_orbit_time_shift_iff Φ hZero hAdd x q t).2 hx.2.2
  · intro hy
    have hyT := hTgt hy.1
    have hxS := S.map_target hyT
    obtain ⟨he, t, ht⟩ := hSF (S.symm y) hxS
    rw [S.right_inv hyT] at he ht
    refine ⟨S.symm y, ⟨by linarith [hy.1], ?_, ?_⟩, S.right_inv hyT⟩
    · apply (tendsto_atBot_orbit_time_shift_iff Φ hZero hAdd (S.symm y) p t).1
      exact ht ▸ hy.2.1
    · apply (tendsto_atTop_orbit_time_shift_iff Φ hZero hAdd (S.symm y) q t).1
      exact ht ▸ hy.2.2

set_option maxHeartbeats 7200000 in
/-- The critical value at the top of the regular band can
be lowered arbitrarily far inside that band. Any section
in the old band and any section inside the shortened band
are identified smoothly along the original flow. -/
theorem exists_lower_morse_critical_value_with_transverse_sections
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞ (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    {q : M} {d a b c : ℝ} (hda : d < a) (haq : a < f q)
    (hb : b ∈ Ioo d (f q)) (hc : c ∈ Ioo d a)
    (hPos : ∀ y, f y ∈ Ioo d (f q) → (0 : ℝ) < mfderiv (Model D) R f y (W y))
    (T : OpenPartialHomeomorph M (E × V))
    (hT : ContMDiffOn (Model D) (Model (E × V)) ∞ T T.source)
    (hTi : ContMDiffOn (Model (E × V)) (Model D) ∞ T.symm T.target)
    (h₀ : T q = 0) (hHeight : ∀ y ∈ T.source, f y = f q + quadraticMorseFunction (T y))
    {U : Set M} (hU : IsOpen U) (hqU : q ∈ U) (hUS : U ⊆ T.source)
    (hMatch : ∀ y ∈ U, W y = morseChartGradientField T y) :
    ∃ (g : M → ℝ) (S : OpenPartialHomeomorph M M),
      ContMDiff (Model D) R ∞ g ∧ (∀ l u : ℝ, IsCompact (g ⁻¹' Icc l u)) ∧
      g q = a ∧ (∀ y, g y ≤ f y) ∧
      (∃ K ⊆ f ⁻¹' Ioi d, IsCompact K ∧ EqOn g f Kᶜ) ∧
      {y | mfderiv (Model D) R g y = 0} = {y | mfderiv (Model D) R f y = 0} ∧
      (∀ y, mfderiv (Model D) R f y = 0 →
        (∃ e : ℝ, g =ᶠ[𝓝 y] fun x => f x + e) ∧ (y ≠ q → g =ᶠ[𝓝 y] f)) ∧
      (∀ y, ∃ s : ℝ, 0 < s ∧
        let dg : ℝ := mfderiv (Model D) R g y (W y)
        let df : ℝ := mfderiv (Model D) R f y (W y)
        dg = s * df) ∧
      f ⁻¹' {b} ⊆ S.source ∧ g ⁻¹' {c} ⊆ S.target ∧
      ContMDiffOn (Model D) (Model D) ∞ S S.source ∧
      ContMDiffOn (Model D) (Model D) ∞ S.symm S.target ∧
      (∀ y ∈ S.source, g (S y) - c = f y - b ∧ ∃ t, S y = Φ (y, t)) ∧
      ∀ p r, S '' HeightSectionConnections f b Φ p r = HeightSectionConnections g c Φ p r := by
  obtain ⟨g, hg, hValue, hBelow, ⟨K, hK, hOff, hKLower, hKCrit, hKPos⟩, hCompactG, hCrit, hGerm, hScale⟩ :=
    exists_lower_morse_critical_value_through_regular_band f hf W hW Φ hΦ hZero hFlow hAdd
      hNonneg hCompact hda haq hPos T hT hTi h₀ hHeight hU hqU hUS hMatch
  have hGNonneg (y : M) : (0 : ℝ) ≤ mfderiv (Model D) R g y (W y) := by
    obtain ⟨s, hs, he⟩ := hScale y
    exact he.symm ▸ mul_nonneg hs.le (hNonneg y)
  have hGPos (y : M) (hy : (0 : ℝ) < mfderiv (Model D) R f y (W y)) :
      (0 : ℝ) < mfderiv (Model D) R g y (W y) := by
    obtain ⟨s, hs, he⟩ := hScale y
    exact he.symm ▸ mul_pos hs hy
  have hFixed (y : M) (hy : mfderiv (Model D) R f y = 0) (hne : y ≠ q) : g =ᶠ[𝓝 y] f := by
    have hyK : y ∈ Kᶜ := fun h => hne (hKCrit y h hy)
    exact (hK.isClosed.isOpen_compl.eventually_mem hyK).mono hOff
  have hfSection (y : M) (hy : f y = b) : (0 : ℝ) < mfderiv (Model D) R f y (W y) :=
    hPos y (hy.symm ▸ hb)
  have hgSection (y : M) (hy : g y = c) : (0 : ℝ) < mfderiv (Model D) R g y (W y) := by
    apply hGPos
    by_cases h : y ∈ K
    · exact hKPos y h (fun he => hc.2.ne (hy.symm.trans ((congrArg g he).trans hValue)))
    · exact hPos y (((hOff h).symm.trans hy).symm ▸ ⟨hc.1, hc.2.trans haq⟩)
  let A := f ⁻¹' Ici b ∩ g ⁻¹' Iic c
  let B := f ⁻¹' Iic b ∩ g ⁻¹' Ici c
  have hBetween (y : M) (hy : y ∈ A ∪ B) : (0 : ℝ) < mfderiv (Model D) R f y (W y) := by
    by_cases h : y ∈ K
    · apply hKPos y h
      rintro rfl
      rcases hy with hy | hy
      · exact hc.2.not_ge (hValue ▸ hy.2)
      · exact hb.2.not_ge hy.1
    · have he := hOff h
      apply hPos
      rcases hy with hy | hy
      · have hl : b ≤ f y := hy.1
        have hu : g y ≤ c := hy.2
        exact ⟨hb.1.trans_le hl, (he ▸ hu : f y ≤ c).trans_lt (hc.2.trans haq)⟩
      · have hl : c ≤ g y := hy.2
        have hu : f y ≤ b := hy.1
        exact ⟨hc.1.trans_le (he ▸ hl), hu.trans_lt hb.2⟩
  obtain ⟨S, hSrc, hTgt, hS, hSi, hSF, _⟩ :=
    exists_flow_partial_diffeomorph_between_compact_height_sections f g hf hg W hW Φ hΦ
      hZero hFlow hAdd hCompact hNonneg hGNonneg hK hOff b c hfSection hgSection
      (fun y hy => ⟨hBetween y hy, hGPos y (hBetween y hy)⟩)
  exact ⟨g, S, hg, hCompactG, hValue, hBelow, ⟨K, hKLower, hK, hOff⟩, hCrit,
    fun y hy => ⟨hGerm y hy, hFixed y hy⟩, hScale, hSrc, hTgt, hS, hSi, hSF,
    image_heightSectionConnections_of_flow_transport f g b c Φ hZero hAdd S hSrc hTgt hSF⟩

end

end Uniruledness.AbelianCover
