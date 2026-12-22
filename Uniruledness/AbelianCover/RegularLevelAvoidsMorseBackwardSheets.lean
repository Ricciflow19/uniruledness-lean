import Uniruledness.AbelianCover.CompactRegularEndDouble
import Uniruledness.AbelianCover.CompactEnvelopeCountableAvoidance
import Uniruledness.AbelianCover.DenseFlowInvariantRegularSection
import Uniruledness.AbelianCover.GradientFlowAgreementOnHeightIntervals

/-! Countably many backward sheets of positive-codimension
can be avoided densely on a regular height level. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 10900000 in
/-- On a regular height level, every nonempty open subset
contains a point whose backward orbit avoids the specified
countably many critical basins, each covered by smooth
images of positive codimension. -/
theorem exists_point_in_open_regular_level_avoiding_countable_backward_sheets
    (f : M → ℝ) (hf : ContMDiff (Model I) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model I) y)
    (hW : ContMDiff (Model I) ((Model I).prod (Model I)) ∞ (fun y => TotalSpace.mk' (I → ℝ) y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model I).prod R) (Model I) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x) (hFlow : ∀ x, IsMIntegralCurve (I := Model I) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model I) R f x (W x))
    {b δ : ℝ} (hδ : 0 < δ) (hK : IsCompact (f ⁻¹' Icc (b - δ) (b + δ)))
    (hReg : ∀ x, f x ∈ Icc (b - δ) (b + δ) → mfderiv (Model I) R f x ≠ 0)
    (hSlope : ∀ x, f x = b → (0 : ℝ) < mfderiv (Model I) R f x (W x))
    (P : Set M) [Countable P]
    (hSheets : ∀ p : P, ∀ G : Opens M,
      ∃ n : ℕ, n < Fintype.card I ∧
        let E := EuclideanSpace ℝ (Fin n)
        ∃ (B : ℕ → Opens E) (j : ∀ k, B k → G),
          (∀ k, ContMDiff 𝓘(ℝ, E) (Model I) ∞ (j k)) ∧
          {x : G | Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p.val)} = ⋃ k, range (j k))
    {A : Set {x : M // f x = b}} (hA : IsOpen A) (hAN : A.Nonempty) :
    ∃ x ∈ A, ∀ p : P, ¬ Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p.val) := by
  classical
  let l := b - δ / 2
  let u := b + δ / 2
  let ε := δ / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hSep : l + ε ≤ u - ε := by dsimp [l, u, ε]; linarith
  have hK' : IsCompact (f ⁻¹' Icc (l - ε) (u + ε)) :=
    hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
      (preimage_mono (Icc_subset_Icc (by dsimp [l, ε]; linarith) (by dsimp [u, ε]; linarith)))
  let G : Opens M := ⟨f ⁻¹' Ioo (l - ε) (u + ε), isOpen_Ioo.preimage hf.continuous⟩
  obtain ⟨c, hComp, hT2, hMan, hInc⟩ :=
    exists_compact_double_of_regular_ended_height_band f hf hε hSep hK' (by
      intro x hx
      apply hReg
      rcases hx with hl | hu
      · exact ⟨by dsimp [l, ε] at hl; linarith [hl.1], by dsimp [l, ε] at hl; linarith [hl.2]⟩
      · exact ⟨by dsimp [u, ε] at hu; linarith [hu.1], by dsimp [u, ε] at hu; linarith [hu.2]⟩)
  let M' := OpenOverlapGlue c
  letI : ChartedSpace (I → ℝ) M' := openOverlapChartedSpace (E := I → ℝ) c
  let : CompactSpace M' := hComp
  let : T2Space M' := hT2
  let : IsManifold (Model I) ∞ M' := hMan
  have h (p : P) := hSheets p G
  choose n hn B j hj hCov using h
  let S := {x : M | ∀ p : P, ¬ Tendsto (fun t => Φ (x, t)) atBot (𝓝 p.val)}
  have hInv : ∀ x ∈ S, ∀ t, Φ (x, t) ∈ S := by
    intro x hx t p hLim
    exact hx p ((tendsto_atBot_orbit_time_shift_iff Φ hZero hAdd x p.val t).mp hLim)
  refine exists_point_in_open_regular_level_of_flow_invariant_avoidance f hf W hW Φ hΦ
    hZero hFlow hAdd hNonneg hSlope hInv ?_ hA hAN
  intro x hx V hV hxV
  have hxG : x ∈ G := by
    change f x ∈ Ioo (l - ε) (u + ε)
    rw [hx]
    dsimp [l, u, ε]
    exact ⟨by linarith, by linarith⟩
  have hVN : ((Subtype.val : G → M) ⁻¹' V).Nonempty := ⟨⟨x, hxG⟩, hxV⟩
  obtain ⟨y, hyV, hy⟩ := exists_mem_open_avoiding_countable_lower_dimensional_images
    (openOverlapGlueInl c) (openOverlapGlueInl_isOpenEmbedding c) hInc
    (hV.preimage continuous_subtype_val) hVN (fun k : P × ℕ => n k.1)
    (fun k => B k.1 k.2) (fun k => j k.1 k.2) (fun k => hj k.1 k.2)
    (fun k => by simpa only [Module.finrank_fintype_fun_eq_card] using hn k.1)
  refine ⟨y.val, hyV, ?_⟩
  intro p hLim
  have hy' : y ∈ {x : G | Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p.val)} := hLim
  rw [hCov p] at hy'
  obtain ⟨m, w, hw⟩ := mem_iUnion.mp hy'
  exact hy (p, m) w hw.symm

end

end Uniruledness.AbelianCover
