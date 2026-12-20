import Uniruledness.AbelianCover.CompactMorseChartPieceGluing
import Uniruledness.AbelianCover.MorseHeightWidthCore
import Uniruledness.AbelianCover.QuadraticMorseSurgery

/-! Glue the two transverse width cores at the common height. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

variable {E V D M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [T2Space M] [ChartedSpace D M]

set_option maxHeartbeats 7000000 in
/-- Two compatible chart pieces can be glued around the width core.
The two compact images can meet only on the level of the join. -/
theorem exists_glued_morse_chart_of_matching_height_width_cores
    (f : M → ℝ) (h : ℝ → ℝ) (hh : Continuous h) {l c u m : ℝ}
    (hlc : l ≤ c) (hcu : c ≤ u) (hc : h c = m)
    (hLow : ∀ s ∈ Icc l c, h s ≤ m) (hHigh : ∀ s ∈ Icc c u, m ≤ h s)
    (P Q : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hP : ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ P P.source)
    (hPi : ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ P.symm P.target)
    (hQ : ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ Q Q.source)
    (hQi : ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ Q.symm Q.target)
    (hPH : ∀ z ∈ P.source, f (P z) = h z.1 + quadraticMorseFunction z.2)
    (hQH : ∀ z ∈ Q.source, f (Q z) = h z.1 + quadraticMorseFunction z.2)
    (hPS : morseHeightWidthRegion h m 0 l c ⊆ P.source)
    (hQS : morseHeightWidthRegion h m 0 c u ⊆ Q.source)
    (hGerm : (P : ℝ × (E × V) → M) =ᶠ[𝓝 (c, 0)] Q)
    (hMeet : ∀ (z w : ℝ × (E × V)), z ∈ morseHeightWidthRegion h m 0 l c →
      w ∈ morseHeightWidthRegion h m 0 c u → f (P z) = m → P z = Q w → P z = P (c, 0)) :
    ∃ S : OpenPartialHomeomorph (ℝ × (E × V)) M,
      ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ S S.source ∧
      ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ S.symm S.target ∧
      (∀ z ∈ S.source, f (S z) = h z.1 + quadraticMorseFunction z.2) ∧
      (∀ z ∈ morseHeightWidthRegion h m 0 l c, S z = P z) ∧
      (∀ z ∈ morseHeightWidthRegion h m 0 c u, S z = Q z) ∧
      ∃ ε > 0, ∃ δ > 0, morseHeightWidthRegion h m ε (l - δ) (u + δ) ⊆ S.source := by
  let A : Set (ℝ × (E × V)) := morseHeightWidthRegion h m 0 l c
  let B : Set (ℝ × (E × V)) := morseHeightWidthRegion h m 0 c u
  have hA : IsCompact A := isCompact_morseHeightWidthRegion hh m 0 l c
  have hB : IsCompact B := isCompact_morseHeightWidthRegion hh m 0 c u
  have hcA : (c, (0 : E × V)) ∈ A := ⟨⟨hlc, le_rfl⟩,
    mem_closedBall_self (Real.sqrt_nonneg _), mem_closedBall_self (Real.sqrt_nonneg _)⟩
  have hcB : (c, (0 : E × V)) ∈ B := ⟨⟨le_rfl, hcu⟩,
    mem_closedBall_self (Real.sqrt_nonneg _), mem_closedBall_self (Real.sqrt_nonneg _)⟩
  have hAgree (z : ℝ × (E × V)) (hz : z ∈ A ∩ B) : z = (c, 0) := by
    have hzc : z.1 = c := le_antisymm hz.1.1.2 hz.2.1.1
    have h₁ := hz.1.2.1
    have h₂ := hz.1.2.2
    change z.2.1 ∈ closedBall 0 (Real.sqrt (max (h z.1 - m) 0 + 0)) at h₁
    change z.2.2 ∈ closedBall 0 (Real.sqrt (max (m - h z.1) 0 + 0)) at h₂
    rw [hzc, hc, sub_self, max_self, add_zero, Real.sqrt_zero, closedBall_zero, mem_singleton_iff] at h₁ h₂
    exact Prod.ext hzc (Prod.ext h₁ h₂)
  have hBoundP (z : ℝ × (E × V)) (hz : z ∈ A) : f (P z) ≤ m := by
    have h1 := mem_closedBall_zero_iff.mp hz.2.1
    have h2 := mem_closedBall_zero_iff.mp hz.2.2
    have hhL := hLow z.1 hz.1
    change ‖z.2.1‖ ≤ Real.sqrt (max (h z.1 - m) 0 + 0) at h1
    change ‖z.2.2‖ ≤ Real.sqrt (max (m - h z.1) 0 + 0) at h2
    rw [max_eq_right (sub_nonpos.mpr hhL), add_zero, Real.sqrt_zero] at h1
    rw [max_eq_left (sub_nonneg.mpr hhL), add_zero] at h2
    have hSquare := (Real.le_sqrt (norm_nonneg _) (sub_nonneg.mpr hhL)).mp h2
    rw [hPH _ (hPS hz), quadraticMorseFunction]
    linarith [sq_nonneg ‖z.2.1‖]
  have hBoundQ (z : ℝ × (E × V)) (hz : z ∈ B) : m ≤ f (Q z) := by
    have h1 := mem_closedBall_zero_iff.mp hz.2.1
    have h2 := mem_closedBall_zero_iff.mp hz.2.2
    have hhH := hHigh z.1 hz.1
    change ‖z.2.1‖ ≤ Real.sqrt (max (h z.1 - m) 0 + 0) at h1
    change ‖z.2.2‖ ≤ Real.sqrt (max (m - h z.1) 0 + 0) at h2
    rw [max_eq_left (sub_nonneg.mpr hhH), add_zero] at h1
    have hSquare := (Real.le_sqrt (norm_nonneg _) (sub_nonneg.mpr hhH)).mp h1
    rw [hQH _ (hQS hz), quadraticMorseFunction]
    linarith [sq_nonneg ‖z.2.2‖]
  have hCoincidence (z : ℝ × (E × V)) (hz : z ∈ A) (w : ℝ × (E × V)) (hw : w ∈ B)
      (he : P z = Q w) : z = w := by
    have hAt : f (P z) = m := le_antisymm (hBoundP z hz) ((congrArg f he).symm ▸ hBoundQ w hw)
    have hPP := hMeet z w hz hw hAt he
    have hQQ : Q w = Q (c, 0) := he.symm.trans (hPP.trans hGerm.eq_of_nhds)
    exact (P.injOn (hPS hz) (hPS hcA) hPP).trans ((Q.injOn (hQS hw) (hQS hcB) hQQ).symm)
  obtain ⟨S, hS, hSm, hSi, hSP, hSQ, hPatch⟩ :=
    exists_smooth_chart_gluing_two_compact_pieces P Q hA hB hPS hQS hP hPi hQ hQi
      (fun z hz => hAgree z hz ▸ hGerm) hCoincidence
  have hProfile (z : ℝ × (E × V)) (hz : z ∈ S.source) :
      f (S z) = h z.1 + quadraticMorseFunction z.2 := by
    rcases hPatch z hz with ⟨hzP, he⟩ | ⟨hzQ, he⟩
    · rw [he, hPH _ hzP]
    · rw [he, hQH _ hzQ]
  have hFull : morseHeightWidthRegion h m 0 l u ⊆ S.source := by
    intro z hz
    have ht : z.1 ∈ Icc l u := hz.1
    rcases le_total z.1 c with h | h
    · exact hS (Or.inl ⟨⟨ht.1, h⟩, hz.2⟩)
    · exact hS (Or.inr ⟨⟨h, ht.2⟩, hz.2⟩)
  exact ⟨S, hSm, hSi, hProfile, fun z hz => (hSP z hz).eq_of_nhds, fun z hz => (hSQ z hz).eq_of_nhds,
    exists_widened_morse_height_width_region hh (hlc.trans hcu) S.open_source hFull⟩

end

end Uniruledness.AbelianCover
