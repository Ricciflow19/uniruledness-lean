import Uniruledness.AbelianCover.GradientFlowAgreementOnHeightIntervals

/-! Realize an isotopy of one regular level by changing the
gradient field in a lower regular strip. This moves the
backward-limit sets by the terminal diffeomorphism and
preserves the forward-limit sets. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (I : Type) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 11000000 in
/-- Changing a gradient field in a compact regular strip
below the reference level realizes the terminal diffeomorphism
of its given isotopy on the backward-limit sets. The height
slope is preserved and the forward-limit sets on the reference
level remain the same. -/
theorem exists_gradientFlow_realizing_level_isotopy
    (f : M → ℝ) (hf : ContMDiff (Model I) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model I) x)
    (hW : ContMDiff (Model I) ((Model I).prod (Model I)) ∞
      (fun x => TotalSpace.mk' (I → ℝ) x (W x)))
    {K₀ : Set M} (hK₀ : IsCompact K₀) (hOff : ∀ x ∉ K₀, W x = 0)
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model I).prod R) (Model I) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model I) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model I) R f x (W x))
    {l u a₀ a₁ a₂ b : ℝ} (hl : l < a₀) (ha₀ : a₀ < a₁) (ha₁ : a₁ < a₂)
    (ha₂ : a₂ < b) (hb : b < u)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hPos : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (Model I) R f x (W x))
    [Nonempty {x : M // f x = b}] {d : ℕ} (A : RegularLevelAtlas (I := I) f b d) :
    let N := {x : M // f x = b}
    letI := A.chartedSpace
    ∀ (S : OpenPartialHomeomorph (N × ℝ) (N × ℝ)),
      S.source = (univ : Set N) ×ˢ Ioo (-1 : ℝ) 2 → S.target = S.source →
      ContMDiffOn ((Model (Fin d)).prod R) ((Model (Fin d)).prod R) ∞ S S.source →
      ContMDiffOn ((Model (Fin d)).prod R) ((Model (Fin d)).prod R) ∞ S.symm S.target →
      (∀ z ∈ S.source, (S z).2 = z.2) → (∀ x : N, S (x, 0) = (x, 0)) →
      ∃ (V : ∀ x : M, TangentSpace (Model I) x) (Ψ : M × ℝ → M),
        ContMDiff (Model I) ((Model I).prod (Model I)) ∞
          (fun x => TotalSpace.mk' (I → ℝ) x (V x)) ∧
        ContMDiff ((Model I).prod R) (Model I) ∞ Ψ ∧
        (∀ x, Ψ (x, 0) = x) ∧
        (∀ x, IsMIntegralCurve (I := Model I) (fun t => Ψ (x, t)) V) ∧
        (∀ x s t, Ψ (x, s + t) = Ψ (Ψ (x, s), t)) ∧
        (∀ x, mfderiv (Model I) R f x (V x) = mfderiv (Model I) R f x (W x)) ∧
        (∀ x, f x ∉ Icc a₁ a₂ → V x = W x) ∧
        (∀ (x : N) p, Tendsto (fun t => Ψ ((S (x, 1)).1.val, t)) atBot (𝓝 p) ↔
          Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p)) ∧
        ∀ (x : N) q, Tendsto (fun t => Ψ (x.val, t)) atTop (𝓝 q) ↔
          Tendsto (fun t => Φ (x.val, t)) atTop (𝓝 q) := by
  dsimp only
  let N := {x : M // f x = b}
  let := A.chartedSpace
  let := A.isManifold
  intro S hSrc hTgt hS hSi hTime hS₀
  have hL₁ : l < a₁ := hl.trans ha₀
  have hLb : l < b := hL₁.trans (ha₁.trans ha₂)
  have ha : a₀ ∈ Ioo l u := ⟨hl, ha₀.trans (ha₁.trans (ha₂.trans hb))⟩
  have hb' : b ∈ Ioo l u := ⟨hLb, hb⟩
  obtain ⟨C, τ, hCS, hCT, hC, hCi, hτ, hOrb, hHeight, _, hCenter⟩ :=
    exists_regularBand_orbitChart f hf W hW Φ hΦ hZero hFlow hAdd hNonneg hK hPos hb' A
  let σ (z : N × ℝ) := τ (z.1.val, z.2)
  have hσ : ContMDiffOn ((Model (Fin d)).prod R) R ∞ σ C.source := by
    have hPair : ContMDiff ((Model (Fin d)).prod R) ((Model I).prod R) ∞
        (fun z : N × ℝ => (z.1.val, z.2)) :=
      (A.contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd
    refine hτ.comp hPair.contMDiffOn ?_
    intro z hz
    have ht : z.2 ∈ Ioo l u := (show z ∈ (univ : Set N) ×ˢ Ioo l u from hCS ▸ hz).2
    have hx : z.1.val ∈ f ⁻¹' Ioo l u := by
      change f z.1.val ∈ Ioo l u
      rw [z.1.property]
      exact hb'
    exact ⟨hx, ht⟩
  have hNormalize (x : M) (hx : x ∈ C.target) :
      let slope : ℝ := mfderiv (Model I) R f x (W x)
      0 < slope ∧ slope • regularHeightChartLift (D := Fin d → ℝ) (E := I → ℝ) C x = W x := by
    let slope : ℝ := mfderiv (Model I) R f x (W x)
    change 0 < slope ∧ slope • regularHeightChartLift C x = W x
    have hxMem : x ∈ f ⁻¹' Ioo l u := hCT ▸ hx
    have hx' : f x ∈ Ioo l u := hxMem
    have hSlope : 0 < slope := hPos x (Ioo_subset_Icc_self hx')
    have hLift := regularHeightChartLift_eq_normalized_field_of_orbitChart
      f hf W Φ hFlow C hC hHeight (Subtype.val : N → M) σ hσ hOrb hx hSlope
    change regularHeightChartLift C x = slope⁻¹ • W x at hLift
    refine ⟨hSlope, ?_⟩
    rw [hLift, smul_smul, mul_inv_cancel₀ hSlope.ne', one_smul]
  have hSRange : (univ : Set N) ×ˢ Icc (0 : ℝ) 1 ⊆ S.source := by
    rw [hSrc]
    exact prod_mono subset_rfl (fun t ht => ⟨(by norm_num : (-1 : ℝ) < 0).trans_le ht.1,
      ht.2.trans_lt (by norm_num)⟩)
  obtain ⟨H, hHS, hHT, hH, hHi, hKeep, hH₀, hH₁⟩ :=
    exists_stationary_product_isotopy S hS hSi hTime hSRange (hTgt.symm ▸ hSRange) ha₁
  let T := H.trans C
  obtain ⟨V, hTS, hTT, hT, hTi, hTHeight, hV, hSlopeEq, hMatch, hSupport, hTLift⟩ :=
    exists_gradientField_isotopy_in_regular_band f hf W hW C hC hCi hL₁ (ha₂.trans hb)
      hCS hCT hHeight hNormalize H hHS hHT hH hHi hKeep
      (fun x => (S (x, 0)).1) (fun x => (S (x, 1)).1) hH₀ hH₁
  obtain ⟨Ψ, hΨ, hZero', hFlow', hAdd'⟩ :=
    exists_smooth_manifoldFlow_of_compact_support V hV hK₀ (fun x hx => hSupport x (hOff x hx))
  have hNonneg' (x : M) : (0 : ℝ) ≤ mfderiv (Model I) R f x (V x) :=
    (hSlopeEq x).symm ▸ hNonneg x
  have hPos' (x : M) (hx : f x ∈ Icc l u) : (0 : ℝ) < mfderiv (Model I) R f x (V x) :=
    (hSlopeEq x).symm ▸ hPos x hx
  have hBelow (x : M) (hx : f x < a₁) (t : ℝ) (ht : t ≤ 0) : Φ (x, t) = Ψ (x, t) := by
    have hMono := monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) V Ψ hFlow' hNonneg' x
    have hInit : f (Ψ (x, 0)) < a₁ := by rwa [hZero']
    have hEnd : f (Ψ (x, t)) < a₁ := (hMono ht).trans_lt hInit
    exact eq_gradientFlows_on_unchanged_height_interval f hf.continuous W V Φ Ψ
      (hW.of_le (by simp)) hΨ.continuous hZero hZero' hFlow hFlow' isOpen_Iio ordConnected_Iio
      (fun y hy => hMatch y (fun hz => (not_le_of_gt hy) hz.1)) x hMono t hx hEnd
  have hAbove (x : M) (hx : a₂ < f x) (t : ℝ) (ht : 0 ≤ t) : Φ (x, t) = Ψ (x, t) := by
    have hMono := monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) V Ψ hFlow' hNonneg' x
    have hInit : a₂ < f (Ψ (x, 0)) := by rwa [hZero']
    have hEnd : a₂ < f (Ψ (x, t)) := hInit.trans_le (hMono ht)
    exact eq_gradientFlows_on_unchanged_height_interval f hf.continuous W V Φ Ψ
      (hW.of_le (by simp)) hΨ.continuous hZero hZero' hFlow hFlow' isOpen_Ioi ordConnected_Ioi
      (fun y hy => hMatch y (fun hz => (not_le_of_gt hy) hz.2)) x hMono t hx hEnd
  refine ⟨V, Ψ, hV, hΨ, hZero', hFlow', hAdd', hSlopeEq, hMatch, ?_, ?_⟩
  · intro x p
    let y := C (x, a₀)
    have hy : f y = a₀ := hHeight _ (hCS.symm ▸ ⟨mem_univ _, ha⟩)
    have hBase : T (x, a₀) = y := by
      change C (H (x, a₀)) = C (x, a₀)
      rw [hH₀ x a₀ ha₀.le, hS₀ x]
    have hEnd : T (x, b) = (S (x, 1)).1.val := by
      change C (H (x, b)) = (S (x, 1)).1.val
      rw [hH₁ x b ha₂.le, hCenter]
    obtain ⟨t, ht⟩ := exists_flow_level_transport_along_regularHeightChart f hf V hV Ψ hΨ
      hZero' hFlow' hNonneg' hK hPos' T (hTS.trans hCS) (hTT.trans hCT) hT hTi hTHeight
      (fun w => (mfderiv (Model I) R f w (W w) : ℝ)) hTLift x ha hb'
    have hΨHit : Ψ (y, t) = (S (x, 1)).1.val := hBase.symm ▸ ht.trans hEnd
    have hΦHit : y = Φ (x.val, τ (x.val, a₀)) := hOrb (x, a₀)
    have heq : (fun s => Φ (y, s)) =ᶠ[atBot] (fun s => Ψ (y, s)) :=
      (eventually_le_atBot (0 : ℝ)).mono (fun s hs => hBelow y (hy.symm ▸ ha₀) s hs)
    calc
      Tendsto (fun s => Ψ ((S (x, 1)).1.val, s)) atBot (𝓝 p) ↔
          Tendsto (fun s => Ψ (y, s)) atBot (𝓝 p) := by
            rw [← hΨHit]
            exact tendsto_atBot_orbit_time_shift_iff Ψ hZero' hAdd' y p t
      _ ↔ Tendsto (fun s => Φ (y, s)) atBot (𝓝 p) :=
          ⟨fun h => h.congr' heq.symm, fun h => h.congr' heq⟩
      _ ↔ Tendsto (fun s => Φ (x.val, s)) atBot (𝓝 p) := by
          rw [hΦHit]
          exact tendsto_atBot_orbit_time_shift_iff Φ hZero hAdd x.val p (τ (x.val, a₀))
  · intro x q
    have heq : (fun t => Φ (x.val, t)) =ᶠ[atTop] (fun t => Ψ (x.val, t)) :=
      (eventually_ge_atTop (0 : ℝ)).mono (fun t ht => hAbove x.val (x.property.symm ▸ ha₂) t ht)
    exact ⟨fun h => h.congr' heq.symm, fun h => h.congr' heq⟩

end

end Uniruledness.AbelianCover
