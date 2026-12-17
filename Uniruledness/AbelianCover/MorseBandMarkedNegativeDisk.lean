import Uniruledness.AbelianCover.CompactMorseChartSetsFlow
import Uniruledness.AbelianCover.MarkedMorseDiskFlow
import Uniruledness.AbelianCover.MorseGradientAsymptoticAxes

/-! A compact Morse band admits a common flow carrying the
entire negative disk from its marked level to its center. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {F M ι : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold (J F) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [Finite ι]
  {D E : ι → Type}
  [∀ i, NormedAddCommGroup (D i)] [∀ i, InnerProductSpace ℝ (D i)] [∀ i, FiniteDimensional ℝ (D i)]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

set_option maxHeartbeats 13800000 in
/-- Prescribe the full negative disk of one critical point in a compact
Morse band. If no other critical height lies in that disk's height range,
a common gradient-like flow retains its marked radial trajectories. -/
theorem exists_morseBand_flow_with_marked_negative_disk
    (f : M → ℝ) (hf : ContMDiff (J F) R ∞ f)
    (p : ι → M) (hp : Injective p)
    (c : ∀ i, OpenPartialHomeomorph M (D i × E i))
    (hc : ∀ i, ContMDiffOn (J F) (J (D i × E i)) ∞ (c i) (c i).source)
    (hci : ∀ i, ContMDiffOn (J (D i × E i)) (J F) ∞ (c i).symm (c i).target)
    (hpC : ∀ i, p i ∈ (c i).source) (h₀ : ∀ i, c i (p i) = 0)
    (hQ : ∀ i x, x ∈ (c i).source → f x = f (p i) + quadraticMorseFunction (c i x))
    {l l' u' u : ℝ} (hl : l < l') (hu : u' < u)
    (hK : IsCompact (f ⁻¹' Icc l u)) (hP : ∀ i, f (p i) ∈ Ioo l' u')
    (hCrit : ∀ x, f x ∈ Icc l u → mfderiv (J F) R f x = 0 → x ∈ range p)
    (i₀ : ι) {r : ℝ} (hr : 0 ≤ r) (hLow : l' < f (p i₀) - r ^ 2)
    (hSep : ∀ i, i ≠ i₀ → f (p i) ∉ Icc (f (p i₀) - r ^ 2) (f (p i₀)))
    (hDisk : ∀ z : D i₀, ‖z‖ ≤ r → (z, (0 : E i₀)) ∈ (c i₀).target) :
    ∃ A : CompactGradientLikeFlow (D := F) f,
      (∀ x, f x ∈ Icc l' u' → x ∉ range p → (0 : ℝ) < mfderiv (J F) R f x (A.field x)) ∧
      (∃ U : Set M, IsOpen U ∧ p i₀ ∈ U ∧ U ⊆ (c i₀).source ∧
        ∀ x ∈ U, A.field x = morseChartGradientField (c i₀) x) ∧
      (∀ x, Tendsto (fun t => A.flow (x, t)) atTop (𝓝 (p i₀)) →
        ∀ᶠ t in atTop, A.flow (x, t) ∈ (c i₀).source ∧ (c i₀ (A.flow (x, t))).2 = 0) ∧
      ∀ z : D i₀, ‖z‖ ≤ r →
        (∀ t ≥ 0, A.flow ((c i₀).symm (z, 0), t) = (c i₀).symm (Real.exp (-t) • z, 0)) ∧
        Tendsto (fun t => A.flow ((c i₀).symm (z, 0), t)) atTop (𝓝 (p i₀)) := by
  classical
  let S : Set (D i₀ × E i₀) := closedBall (0 : D i₀) r ×ˢ {0}
  let B₀ : Set M := (c i₀).symm '' S
  have hS (z : D i₀ × E i₀) (hz : z ∈ S) : z ∈ (c i₀).target := by
    obtain ⟨z, w⟩ := z
    obtain ⟨hz, hw⟩ := hz
    have hw' : w = 0 := mem_singleton_iff.mp hw
    subst w
    exact hDisk z (mem_closedBall_zero_iff.mp hz)
  have hKS : IsCompact S := (isCompact_closedBall (0 : D i₀) r).prod isCompact_singleton
  have hB₀ : IsCompact B₀ := hKS.image_of_continuousOn ((c i₀).continuousOn_symm.mono hS)
  have hCenter : p i₀ ∈ B₀ := by
    have h0S : (0 : D i₀ × E i₀) ∈ S := ⟨mem_closedBall_self hr, mem_singleton _⟩
    exact ⟨0, h0S, h₀ i₀ ▸ (c i₀).left_inv (hpC i₀)⟩
  have hVal (x : M) (hx : x ∈ B₀) :
      x ∈ (c i₀).source ∧ f x ∈ Icc (f (p i₀) - r ^ 2) (f (p i₀)) := by
    obtain ⟨⟨z, w⟩, hzw, rfl⟩ := hx
    have hZT := hS (z, w) hzw
    have hs := (c i₀).map_target hZT
    have hw : w = 0 := mem_singleton_iff.mp hzw.2
    have hNorm : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hzw.1
    refine ⟨hs, ?_⟩
    rw [hQ i₀ _ hs, (c i₀).right_inv hZT, hw, quadraticMorseFunction, norm_zero, zero_pow (by decide), zero_sub]
    have hSq := (sq_le_sq₀ (norm_nonneg z) hr).mpr hNorm
    exact ⟨by linarith, by linarith [sq_nonneg ‖z‖]⟩
  let B (i : ι) : Set M := if i = i₀ then B₀ else {p i}
  have hB (i : ι) : IsCompact (B i) := by
    by_cases h : i = i₀ <;> simp only [B, h, ite_true, ite_false, hB₀, isCompact_singleton]
  have hpB (i : ι) : p i ∈ B i := by
    by_cases h : i = i₀
    · subst i
      simpa [B] using hCenter
    · simp [B, h]
  have hBU (i : ι) : B i ⊆ (c i).source ∩ f ⁻¹' Ioo l' u' := by
    by_cases h : i = i₀
    · subst i
      intro x hx
      have hx₀ : x ∈ B₀ := by simpa [B] using hx
      obtain ⟨hs, hh⟩ := hVal x hx₀
      exact ⟨hs, hLow.trans_le hh.1, hh.2.trans_lt (hP i₀).2⟩
    · intro x hx
      have hxP : x = p i := by simpa [B, h] using hx
      exact hxP.symm ▸ ⟨hpC i, hP i⟩
  have hB₀Disj (i : ι) (hi : i ≠ i₀) : Disjoint B₀ {p i} := by
    rw [disjoint_singleton_right]
    exact fun h => hSep i hi (hVal _ h).2
  have hDisj : Pairwise (Disjoint on B) := by
    intro i j hij
    change Disjoint (B i) (B j)
    by_cases hi : i = i₀
    · subst i
      simpa [B, hij.symm] using hB₀Disj j hij.symm
    · by_cases hj : j = i₀
      · subst j
        simpa [B, hi] using (hB₀Disj i hi).symm
      · simpa [B, hi, hj] using hp.ne hij
  obtain ⟨A, U, hU, _, hPos, hModel⟩ :=
    exists_compactMorseBand_flow_matching_compactChartSets f hf p c hc hci h₀ hQ hl hu hK hCrit
      B hB hpB hBU hDisj
  have hAll (z : D i₀) (hz : ‖z‖ ≤ r) :
      (z, (0 : E i₀)) ∈ (c i₀).target ∧ (c i₀).symm (z, 0) ∈ U i₀ := by
    refine ⟨hDisk z hz, (hU i₀).2.1 ?_⟩
    have hMem : (c i₀).symm (z, (0 : E i₀)) ∈ B₀ :=
      ⟨(z, 0), ⟨mem_closedBall_zero_iff.mpr hz, mem_singleton _⟩, rfl⟩
    simpa [B] using hMem
  have hpU : p i₀ ∈ U i₀ := (hU i₀).2.1 (hpB i₀)
  refine ⟨A, hPos, ⟨U i₀, (hU i₀).1, hpU, (hU i₀).2.2.1, (hU i₀).2.2.2⟩,
    ?_, morseGradientFlow_on_marked_negative_disk (c i₀) (hpC i₀) (h₀ i₀) A.flow
    (hU i₀).1 (hU i₀).2.2.1 hr hAll (fun z {_ _} => hModel i₀ z)⟩
  intro x hLim
  have hEventually := eventually_morseGradientFlow_on_negative_axis (c i₀) A.flow A.flow_zero A.flow_add
    (hU i₀).1 (hU i₀).2.2.1 (fun z {_ _} => hModel i₀ z) hpU (h₀ i₀) hLim
  exact ((hLim.eventually ((hU i₀).1.eventually_mem hpU)).mono fun _ ht => (hU i₀).2.2.1 ht).and hEventually

end

end Uniruledness.AbelianCover
