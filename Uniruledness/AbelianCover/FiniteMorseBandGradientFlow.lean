import Uniruledness.AbelianCover.FiniteCriticalGradientField
import Uniruledness.AbelianCover.CompactNondecreasingHeightField
import Uniruledness.AbelianCover.MorseGradientStableDisks

/-! One globally height-nondecreasing flow can follow the
specified quadratic model near every critical point of a
compact Morse band. -/

namespace Uniruledness.AbelianCover

open Bundle Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {F M ι : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [Finite ι]
  {E V : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 5200000 in
/-- On a compact height band with finitely many critical points,
a common flow can match all the prescribed Morse models.
It is globally nondecreasing in height and strictly increases
the height off the critical points in the interior band. -/
theorem exists_finiteMorseBand_gradientLikeFlow
    (f : M → ℝ) (hf : ContMDiff (Model F) R ∞ f)
    (p : ι → M) (hp : Injective p)
    (c : ∀ i, OpenPartialHomeomorph M (E i × V i))
    (hc : ∀ i, ContMDiffOn (Model F) (Model (E i × V i)) ∞ (c i) (c i).source)
    (hci : ∀ i, ContMDiffOn (Model (E i × V i)) (Model F) ∞ (c i).symm (c i).target)
    (hpC : ∀ i, p i ∈ (c i).source) (h₀ : ∀ i, c i (p i) = 0)
    (hQ : ∀ i x, x ∈ (c i).source → f x = f (p i) + quadraticMorseFunction (c i x))
    {l l' u' u : ℝ} (hl : l < l') (hu : u' < u)
    (hpBand : ∀ i, f (p i) ∈ Ioo l' u') (hK : IsCompact (f ⁻¹' Icc l u))
    (hCrit : ∀ x, f x ∈ Icc l u → mfderiv (Model F) R f x = 0 → x ∈ range p) :
    ∃ (U : ι → Set M) (W : ∀ x : M, TangentSpace (Model F) x) (Φ : M × ℝ → M),
      (∀ i, IsOpen (U i) ∧ p i ∈ U i ∧ U i ⊆ (c i).source) ∧
      ContMDiff (Model F) ((Model F).prod (Model F)) ∞ (fun x => TotalSpace.mk' F x (W x)) ∧
      ContMDiff ((Model F).prod R) (Model F) ∞ Φ ∧
      (∀ x, Φ (x, 0) = x) ∧
      (∀ x, IsMIntegralCurve (I := Model F) (fun t => Φ (x, t)) W) ∧
      (∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t)) ∧
      (∀ x, (0 : ℝ) ≤ mfderiv (Model F) R f x (W x)) ∧
      (∀ x, f x ∈ Icc l' u' → x ∉ range p → (0 : ℝ) < mfderiv (Model F) R f x (W x)) ∧
      (∀ i, W (p i) = 0) ∧
      (∀ x, f x ∉ Icc l u → W x = 0) ∧
      (∀ i x, x ∈ U i → W x = morseChartGradientField (c i) x) ∧
      ∀ i (z : E i × V i) {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
        (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ (c i).target ∧
          (c i).symm (quadraticMorseGradientFlow t z) ∈ U i) →
        ∀ t ∈ Ioo a b, Φ ((c i).symm z, t) = (c i).symm (quadraticMorseGradientFlow t z) := by
  let K := f ⁻¹' Icc l u
  let A := f ⁻¹' Icc l' u'
  let O := f ⁻¹' Ioo l' u'
  have hO : IsOpen O := isOpen_Ioo.preimage hf.continuous
  have hOA : O ⊆ A := preimage_mono Ioo_subset_Icc_self
  have hA : IsClosed A := isClosed_Icc.preimage hf.continuous
  have hOInt : O ⊆ interior K := interior_maximal
    (fun x hx => ⟨(hl.trans hx.1).le, (hx.2.trans hu).le⟩) hO
  have hAK : A ⊆ interior K := by
    have hWide : f ⁻¹' Ioo l u ⊆ interior K := interior_maximal
      (preimage_mono Ioo_subset_Icc_self) (isOpen_Ioo.preimage hf.continuous)
    exact fun x hx => hWide (show f x ∈ Ioo l u from ⟨hl.trans_le hx.1, hx.2.trans_lt hu⟩)
  have hReg (x : M) (hx : x ∈ K \ range p) : mfderiv (Model F) R f x ≠ 0 :=
    fun h => hx.2 (hCrit x hx.1 h)
  let B (i : ι) (x : M) : TangentSpace (Model F) x := morseChartGradientField (c i) x
  have hB (i : ι) := contMDiffOn_morseChartGradientField (c i) (hc i) (hci i)
  have hB₀ (i : ι) : B i (p i) = 0 := morseChartGradientField_eq_zero_at_center (F := F) (c i) (h₀ i)
  have hBPos (i : ι) (x : M) (hx : x ∈ (c i).source) (hne : x ≠ p i) :
      (0 : ℝ) < mfderiv (Model F) R f x (B i x) :=
    mfderiv_morseChartGradientField_pos hf (c i) (hci i) (hpC i) (h₀ i) (hQ i) hx hne
  obtain ⟨C, W₀, U₀, _, _, hW₀, hU₀, hW₀Zero, hPos⟩ :=
    exists_compactlySupported_gradientLikeField_matching_finite p hp f hf hK
      (fun i => hOInt (hpBand i)) hReg (fun i => (c i).source) (fun i => (c i).open_source)
      hpC B hB hB₀ hBPos
  have hSlope (x : M) (hx : x ∈ K) : (0 : ℝ) ≤ mfderiv (Model F) R f x (W₀ x) := by
    by_cases hr : x ∈ range p
    · obtain ⟨i, rfl⟩ := hr
      rw [hW₀Zero i, map_zero]
      exact le_rfl
    · exact (hPos x ⟨hx, hr⟩).le
  obtain ⟨W, hOff, hW, hMatch, hNonneg⟩ :=
    exists_compact_nonnegative_heightField_matching f W₀ hW₀ hA hAK hSlope
  obtain ⟨Φ, hΦ, hZero, hFlow, hAdd⟩ := exists_smooth_manifoldFlow_of_compact_support W hW hK hOff
  let U (i : ι) := U₀ i ∩ O
  have hU (i : ι) : IsOpen (U i) ∧ p i ∈ U i ∧ U i ⊆ (c i).source :=
    ⟨(hU₀ i).1.inter hO, ⟨(hU₀ i).2.1, hpBand i⟩, inter_subset_left.trans (hU₀ i).2.2.1⟩
  have hNear (i : ι) (x : M) (hx : x ∈ U i) : W x = B i x :=
    (hMatch x (hOA hx.2)).trans ((hU₀ i).2.2.2 x hx.1)
  refine ⟨U, W, Φ, hU, hW, hΦ, hZero, hFlow, hAdd, hNonneg, ?_, ?_, hOff, hNear, ?_⟩
  · intro x hx hne
    rw [hMatch x hx]
    exact hPos x ⟨interior_subset (hAK hx), hne⟩
  · exact fun i => (hNear i (p i) (hU i).2.1).trans (hB₀ i)
  · intro i z a b hStart hDomain
    exact morseGradientFlow_eq_quadratic_in_chart_interval (c i) (hci i) W hW Φ hZero hFlow
      (hNear i) z hStart hDomain

end

end Uniruledness.AbelianCover
