import Uniruledness.AbelianCover.CompactMorseChartSetsFlow
import Uniruledness.AbelianCover.MorseGradientAsymptoticAxes
import Uniruledness.AbelianCover.MarkedMorsePositiveDiskFlow
import Uniruledness.AbelianCover.MarkedMorsePositiveSlice

/-! Preserve the full positive Morse disk of a single critical point,
including the exact outgoing belt at its marked regular height. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {M F D E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace F M] [IsManifold (J F) ∞ M]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 12500000 in
/-- A compact Morse band with a single critical center admits a
gradient-like flow preserving the entire designated positive disk.
Its outgoing marked sphere is exactly the backward limiting slice. -/
theorem exists_singleMorseBand_flow_preserving_positive_disk
    (f : M → ℝ) (hf : ContMDiff (J F) R ∞ f)
    {p : M} {l l' u' u r : ℝ} (hl : l < l') (hu : u' < u)
    (hp : l' < f p) (hr : 0 < r) (hUpper : f p + r ^ 2 < u')
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hCrit : ∀ x, f x ∈ Icc l u → mfderiv (J F) R f x = 0 → x = p)
    (c : OpenPartialHomeomorph M (D × E)) (hpC : p ∈ c.source) (h₀ : c p = 0)
    (hc : ContMDiffOn (J F) (J (D × E)) ∞ c c.source)
    (hci : ContMDiffOn (J (D × E)) (J F) ∞ c.symm c.target)
    (hQ : ∀ x ∈ c.source, f x = f p + quadraticMorseFunction (c x))
    (hDisk : ∀ v : E, ‖v‖ ≤ r → ((0 : D), v) ∈ c.target) :
    ∃ A : CompactGradientLikeFlow (D := F) f,
      (∀ x, f x ∈ Icc l' u' → x ≠ p → (0 : ℝ) < mfderiv (J F) R f x (A.field x)) ∧
      (∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ c.source ∧
        (∀ x ∈ U, A.field x = morseChartGradientField c x) ∧
        ∀ z : D × E, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
          (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧
            c.symm (quadraticMorseGradientFlow t z) ∈ U) →
          ∀ t ∈ Ioo a b, A.flow (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z)) ∧
      ∀ x, f x = f p + r ^ 2 →
        ((Tendsto (fun t => A.flow (x, t)) atBot (𝓝 p)) ↔
          ∃ v : E, ‖v‖ = r ∧ x = c.symm (0, v)) := by
  let S := ({0} : Set D) ×ˢ closedBall (0 : E) r
  let B := c.symm '' S
  have hS (z : D × E) (hz : z ∈ S) : z ∈ c.target := by
    obtain ⟨z, w⟩ := z
    obtain ⟨hz, hw⟩ := hz
    have hz' : z = 0 := mem_singleton_iff.mp hz
    subst z
    exact hDisk w (mem_closedBall_zero_iff.mp hw)
  have hB : IsCompact B := (isCompact_singleton.prod (isCompact_closedBall (0 : E) r)).image_of_continuousOn
    (c.continuousOn_symm.mono hS)
  have hpB : p ∈ B := ⟨0, ⟨mem_singleton _, mem_closedBall_self hr.le⟩, h₀ ▸ c.left_inv hpC⟩
  have hBU (x : M) (hx : x ∈ B) : x ∈ c.source ∩ f ⁻¹' Ioo l' u' := by
    obtain ⟨⟨z, v⟩, hzv, rfl⟩ := hx
    have hT := hS (z, v) hzv
    have hs := c.map_target hT
    have hz : z = 0 := mem_singleton_iff.mp hzv.1
    have hv := mem_closedBall_zero_iff.mp hzv.2
    refine ⟨hs, ?_⟩
    change f (c.symm (z, v)) ∈ Ioo l' u'
    rw [hQ _ hs, c.right_inv hT, hz, quadraticMorseFunction, norm_zero, zero_pow (by decide), sub_zero]
    have hvSq := (sq_le_sq₀ (norm_nonneg v) hr.le).mpr hv
    exact ⟨hp.trans_le (le_add_of_nonneg_right (sq_nonneg _)), by change f p + ‖v‖ ^ 2 < u'; linarith⟩
  let P : Unit → M := fun _ => p
  let C : Unit → OpenPartialHomeomorph M (D × E) := fun _ => c
  let B' : Unit → Set M := fun _ => B
  obtain ⟨A, U, hU, _, hPos, hModel⟩ :=
    exists_compactMorseBand_flow_matching_compactChartSets
      (ι := Unit) (D := fun _ => D) (E := fun _ => E) f hf P C
      (fun _ => hc) (fun _ => hci) (fun _ => h₀) (fun _ => hQ) hl hu hK
      (fun x hx hd => ⟨(), (hCrit x hx hd).symm⟩)
      B' (fun _ => hB) (fun _ => hpB) (fun _ => hBU) (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  have hAll (v : E) (hv : ‖v‖ ≤ r) : ((0 : D), v) ∈ c.target ∧ c.symm (0, v) ∈ U () :=
    ⟨hDisk v hv, (hU ()).2.1 ⟨(0, v), ⟨mem_singleton _, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩⟩
  have hpU : p ∈ U () := (hU ()).2.1 hpB
  have hPath := morseGradientFlow_on_marked_positive_disk c hpC h₀ A.flow
    (hU ()).1 (hU ()).2.2.1 hr.le hAll (fun z {_ _} => hModel () z)
  have hAxis (x : M) (hLim : Tendsto (fun t => A.flow (x, t)) atBot (𝓝 p)) :
      ∀ᶠ t in atBot, A.flow (x, t) ∈ c.source ∧ (c (A.flow (x, t))).1 = 0 := by
    have hEventually := eventually_morseGradientFlow_on_positive_axis c A.flow A.flow_zero A.flow_add
      (hU ()).1 (hU ()).2.2.1 (fun z {_ _} => hModel () z) hpU h₀ hLim
    exact ((hLim.eventually ((hU ()).1.eventually_mem hpU)).mono fun _ ht => (hU ()).2.2.1 ht).and hEventually
  have hPos' (x : M) (hx : f x ∈ Icc l' u') (hne : x ≠ p) :
      (0 : ℝ) < mfderiv (J F) R f x (A.field x) :=
    hPos x hx (fun ⟨_, he⟩ => hne he.symm)
  have hSlope (x : M) (hx : f x = f p + r ^ 2) :
      (0 : ℝ) < mfderiv (J F) R f x (A.field x) := by
    apply hPos' x (hx.symm ▸ ⟨hp.le.trans (le_add_of_nonneg_right (sq_nonneg _)), hUpper.le⟩)
    intro he
    rw [he] at hx
    linarith [sq_pos_of_pos hr]
  refine ⟨A, hPos', ⟨U (), (hU ()).1, hpU, (hU ()).2.2.1, (hU ()).2.2.2,
    fun z {_ _} => hModel () z⟩, ?_⟩
  intro x hx
  exact tendsto_morseFlow_iff_mem_marked_positive_sphere hf A c hpC h₀ hQ hr hDisk hSlope hAxis hPath hx

end

end Uniruledness.AbelianCover
