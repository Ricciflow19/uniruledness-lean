import Uniruledness.AbelianCover.TransportedNegativeMorseDisk
import Uniruledness.AbelianCover.MorseCriticalValueLoweringInDiskChart

/-! Move a Morse critical value down through a regular band
by first extending its descending disk chart. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D M E V : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ

set_option maxHeartbeats 4800000 in
/-- Lower a critical value in a sufficiently long smooth
quadratic disk chart aligned with the ambient vector field.
The perturbation changes the slope along that field only
by a positive factor. -/
theorem exists_lower_morse_critical_value_in_aligned_disk_chart_with_band_control
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (p : M) {k b ρ : ℝ} (hkb : k < b) (hbp : b < f p) (hρ : 0 < ρ)
    (T : OpenPartialHomeomorph (E × V) M)
    (hT : ContMDiffOn (Model (E × V)) (Model D) ∞ T T.source)
    (hTi : ContMDiffOn (Model D) (Model (E × V)) ∞ T.symm T.target)
    (hpT : T 0 = p)
    (hHeightT : ∀ z ∈ T.source, f (T z) = quadraticMorseHeight (f p) z)
    (hDomain : closedBall (0 : E) (Real.sqrt (f p - k)) ×ˢ closedBall (0 : V) ρ ⊆ T.source)
    (hAligned : ∀ z ∈ T.source, MorseDiskChartAlignedAt T W z) :
    ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ g p = b ∧ (∀ y, g y ≤ f y) ∧
      (∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ ∧ (∀ y ∈ K, k ≤ g y ∧ f y ≤ f p + ρ ^ 2) ∧
        (∀ y ∈ K, mfderiv (Model D) R f y = 0 → y = p) ∧
        (∀ y ∈ K, y ≠ p → (0 : ℝ) < mfderiv (Model D) R f y (W y))) ∧
      (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
      {y | mfderiv (Model D) R g y = 0} = {y | mfderiv (Model D) R f y = 0} ∧
      (∀ y, mfderiv (Model D) R f y = 0 → ∃ a : ℝ, g =ᶠ[𝓝 y] fun x => f x + a) ∧
      ∀ y, ∃ a : ℝ, 0 < a ∧
        let dg : ℝ := mfderiv (Model D) R g y (W y)
        let df : ℝ := mfderiv (Model D) R f y (W y)
        dg = a * df := by
  obtain ⟨g, hg, hVal, hBelow, ⟨K, hKT, hK, hOff, hBandControl, hKCrit, _⟩, hCrit, hGerm, hModelSlope⟩ :=
    exists_lower_morse_critical_value_in_disk_chart_with_band_control f hf p T hT hTi hpT hHeightT hkb hbp hρ hDomain
  have hCompactG (l u : ℝ) : IsCompact (g ⁻¹' Icc l u) := by
    apply (hK.union (hCompact l u)).of_isClosed_subset (isClosed_Icc.preimage hg.continuous)
    intro y hy
    by_cases hIn : y ∈ K
    · exact Or.inl hIn
    · exact Or.inr (show f y ∈ Icc l u from (hOff hIn) ▸ hy)
  have hOldModel (z : E × V) (hz : z ∈ T.source) (hne : z ≠ 0) :
      0 < fderiv ℝ (f ∘ T) z (quadraticMorseGradientField z) := by
    have hNear : f ∘ T =ᶠ[𝓝 z] quadraticMorseHeight (f p) :=
      (T.open_source.eventually_mem hz).mono hHeightT
    rw [hNear.fderiv_eq, fderiv_quadraticMorseHeight_gradientField]
    apply mul_pos two_pos
    change 0 < ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
    by_contra! hh
    have h₁ : z.1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖z.2‖])
    have h₂ : z.2 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖z.1‖])
    exact hne (Prod.ext h₁ h₂)
  have hKPos (y : M) (hy : y ∈ K) (hne : y ≠ p) :
      (0 : ℝ) < mfderiv (Model D) R f y (W y) := by
    let z := T.symm y
    have hz : z ∈ T.source := T.map_target (hKT hy)
    have hZ : z ≠ 0 := fun he => hne ((T.right_inv (hKT hy)).symm.trans ((congrArg T he).trans hpT))
    obtain ⟨s, hs, hTest⟩ := hAligned z hz
    let df : ℝ := mfderiv (Model D) R f (T z) (W (T z))
    have hfTest : fderiv ℝ (f ∘ T) z (quadraticMorseGradientField z) = s * df := hTest f hf
    have hPos : 0 < df := (mul_pos_iff_of_pos_left hs).mp (hfTest ▸ hOldModel z hz hZ)
    exact T.right_inv (hKT hy) ▸ hPos
  refine ⟨g, hg, hVal, hBelow, ⟨K, hK, hOff, hBandControl, hKCrit, hKPos⟩, hCompactG, hCrit, hGerm, fun y => ?_⟩
  by_cases hy : y ∈ T.target
  · let z := T.symm y
    have hz : z ∈ T.source := T.map_target hy
    rw [← T.right_inv hy]
    let dg : ℝ := mfderiv (Model D) R g (T z) (W (T z))
    let df : ℝ := mfderiv (Model D) R f (T z) (W (T z))
    change ∃ a : ℝ, 0 < a ∧ dg = a * df
    obtain ⟨s, hs, hTest⟩ := hAligned z hz
    have hgTest : fderiv ℝ (g ∘ T) z (quadraticMorseGradientField z) = s * dg := hTest g hg
    have hfTest : fderiv ℝ (f ∘ T) z (quadraticMorseGradientField z) = s * df := hTest f hf
    by_cases hZ : z = 0
    · have hVec : quadraticMorseGradientField z = 0 := by simp [hZ, quadraticMorseGradientField]
      rw [hVec, map_zero] at hgTest hfTest
      have hgZero : dg = 0 := (mul_eq_zero.mp hgTest.symm).resolve_left hs.ne'
      have hfZero : df = 0 := (mul_eq_zero.mp hfTest.symm).resolve_left hs.ne'
      exact ⟨1, one_pos, by rw [hgZero, hfZero, mul_zero]⟩
    · have hgPos : 0 < dg := (mul_pos_iff_of_pos_left hs).mp (hgTest ▸ hModelSlope z hz hZ)
      have hfPos : 0 < df := (mul_pos_iff_of_pos_left hs).mp (hfTest ▸ hOldModel z hz hZ)
      exact ⟨dg / df, div_pos hgPos hfPos, (div_mul_cancel₀ dg hfPos.ne').symm⟩
  · have hyK : y ∈ Kᶜ := fun hy' => hy (hKT hy')
    have he : g =ᶠ[𝓝 y] f := (hK.isClosed.isOpen_compl.eventually_mem hyK).mono hOff
    let dg : ℝ := mfderiv (Model D) R g y (W y)
    let df : ℝ := mfderiv (Model D) R f y (W y)
    change ∃ a : ℝ, 0 < a ∧ dg = a * df
    have hD : dg = df := congrArg (fun L : D →L[ℝ] ℝ => L (W y))
      (mfderiv_toModel_eq_of_eventuallyEq (I := Model D) he)
    exact ⟨1, one_pos, hD.trans (one_mul df).symm⟩

set_option maxHeartbeats 4800000 in
/-- Lower a critical value in a sufficiently long smooth
quadratic disk chart aligned with the ambient vector field.
The perturbation changes the slope along that field only
by a positive factor. -/
theorem exists_lower_morse_critical_value_in_aligned_disk_chart
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (p : M) {k b ρ : ℝ} (hkb : k < b) (hbp : b < f p) (hρ : 0 < ρ)
    (T : OpenPartialHomeomorph (E × V) M)
    (hT : ContMDiffOn (Model (E × V)) (Model D) ∞ T T.source)
    (hTi : ContMDiffOn (Model D) (Model (E × V)) ∞ T.symm T.target)
    (hpT : T 0 = p)
    (hHeightT : ∀ z ∈ T.source, f (T z) = quadraticMorseHeight (f p) z)
    (hDomain : closedBall (0 : E) (Real.sqrt (f p - k)) ×ˢ closedBall (0 : V) ρ ⊆ T.source)
    (hAligned : ∀ z ∈ T.source, MorseDiskChartAlignedAt T W z) :
    ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ g p = b ∧ (∀ y, g y ≤ f y) ∧
      (∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ ∧ K ⊆ f ⁻¹' Ici k ∧
        (∀ y ∈ K, mfderiv (Model D) R f y = 0 → y = p) ∧
        (∀ y ∈ K, y ≠ p → (0 : ℝ) < mfderiv (Model D) R f y (W y))) ∧
      (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
      {y | mfderiv (Model D) R g y = 0} = {y | mfderiv (Model D) R f y = 0} ∧
      (∀ y, mfderiv (Model D) R f y = 0 → ∃ a : ℝ, g =ᶠ[𝓝 y] fun x => f x + a) ∧
      ∀ y, ∃ a : ℝ, 0 < a ∧
        let dg : ℝ := mfderiv (Model D) R g y (W y)
        let df : ℝ := mfderiv (Model D) R f y (W y)
        dg = a * df := by
  obtain ⟨g, hg, hgp, hBelow, ⟨K, hK, hOff, hBound, hCritK, hPosK⟩, hCompactG, hCrit, hGerm, hSlope⟩ :=
    exists_lower_morse_critical_value_in_aligned_disk_chart_with_band_control f hf W hCompact p
      hkb hbp hρ T hT hTi hpT hHeightT hDomain hAligned
  exact ⟨g, hg, hgp, hBelow, ⟨K, hK, hOff, fun y hy => (hBound y hy).1.trans (hBelow y), hCritK, hPosK⟩,
    hCompactG, hCrit, hGerm, hSlope⟩

set_option maxHeartbeats 4700000 in
/-- Through any proper regular band below a Morse point,
lower its value to an intermediate height. The perturbation
is supported in a compact chart region, and the critical
set is preserved. The original height slope along the
ambient field changes by a positive factor. -/
theorem exists_lower_morse_critical_value_through_regular_band
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞
      (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    {p : M} {d b : ℝ} (hdb : d < b) (hbp : b < f p)
    (hPos : ∀ y, f y ∈ Ioo d (f p) → (0 : ℝ) < mfderiv (Model D) R f y (W y))
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (Model D) (Model (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (Model (E × V)) (Model D) ∞ c.symm c.target)
    (h₀ : c p = 0) (hHeight : ∀ y ∈ c.source, f y = f p + quadraticMorseFunction (c y))
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hUS : U ⊆ c.source)
    (hMatch : ∀ y ∈ U, W y = morseChartGradientField c y) :
    ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ g p = b ∧ (∀ y, g y ≤ f y) ∧
      (∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ ∧ K ⊆ f ⁻¹' Ioi d ∧
        (∀ y ∈ K, mfderiv (Model D) R f y = 0 → y = p) ∧
        (∀ y ∈ K, y ≠ p → (0 : ℝ) < mfderiv (Model D) R f y (W y))) ∧
      (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
      {y | mfderiv (Model D) R g y = 0} = {y | mfderiv (Model D) R f y = 0} ∧
      (∀ y, mfderiv (Model D) R f y = 0 → ∃ a : ℝ, g =ᶠ[𝓝 y] fun x => f x + a) ∧
      ∀ y, ∃ a : ℝ, 0 < a ∧
        let dg : ℝ := mfderiv (Model D) R g y (W y)
        let df : ℝ := mfderiv (Model D) R f y (W y)
        dg = a * df := by
  let k := (d + b) / 2
  have hdk : d < k := by dsimp [k]; linarith
  have hkb : k < b := by dsimp [k]; linarith
  obtain ⟨ρ, hρ, T, hDomain, hT, hTi, hpT, hHeightT, _, hAligned⟩ :=
    exists_transported_quadratic_negative_morse_disk f hf W hW Φ hΦ hZero hFlow hAdd
      hNonneg hCompact hdk (hkb.trans hbp) hPos c hc hci h₀ hHeight hU hpU hUS hMatch
  obtain ⟨g, hg, hVal, hBelow, ⟨K, hK, hOff, hKHeight, hKCrit, hKPos⟩, hCompactG, hCrit, hGerm, hScale⟩ :=
    exists_lower_morse_critical_value_in_aligned_disk_chart f hf W hCompact p hkb hbp hρ
      T hT hTi hpT hHeightT hDomain hAligned
  have hKLower : K ⊆ f ⁻¹' Ioi d := fun _ hy => hdk.trans_le (hKHeight hy)
  exact ⟨g, hg, hVal, hBelow, ⟨K, hK, hOff, hKLower, hKCrit, hKPos⟩, hCompactG, hCrit, hGerm, hScale⟩

end

end Uniruledness.AbelianCover
