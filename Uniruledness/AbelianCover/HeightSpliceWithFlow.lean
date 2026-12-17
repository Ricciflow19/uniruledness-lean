import Uniruledness.AbelianCover.HeightSpliceAmbientCharts
import Uniruledness.AbelianCover.RegularFlowCollarTransition
import Uniruledness.AbelianCover.SplicedGradientLikeField
import Uniruledness.AbelianCover.SplicedFlowMarkedLimits

/-! A marked regular splice of two specified height flows extends
the original dynamics on either side of the common collar. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ
private abbrev XModel (d : ℕ) := J (Fin d → ℝ)

variable {I M N : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [ChartedSpace (I → ℝ) N] [IsManifold (J (I → ℝ)) ∞ N]

set_option maxHeartbeats 20100000 in
/-- The marked splice carries one ambient flow. On each outside piece it
keeps the given field, and in the regular collar it keeps the matched
unit-height direction. -/
theorem exists_heightSplice_with_specified_flows
    (f : M → ℝ) (g : N → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hg : ContMDiff (J (I → ℝ)) R ∞ g)
    (A : CompactGradientLikeFlow (D := I → ℝ) f)
    (B : CompactGradientLikeFlow (D := I → ℝ) g)
    {l b a c u : ℝ} (hl : l < b) (hba : b < a) (hac : a < c) (hu : c < u)
    {d : ℕ} (A₀ : RegularLevelAtlas (I := I) f a d) (B₀ : RegularLevelAtlas (I := I) g a d)
    (hK : IsCompact (f ⁻¹' Icc l u)) (hL : IsCompact (g ⁻¹' Icc l u))
    (hPosA : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (J (I → ℝ)) R f x (A.field x))
    (hPosB : ∀ y, g y ∈ Icc l u → (0 : ℝ) < mfderiv (J (I → ℝ)) R g y (B.field y))
    (x₀ : {x // f x = a}) :
    letI := A₀.chartedSpace
    letI := B₀.chartedSpace
    ∀ D : {x // f x = a} ≃ₘ^∞⟮XModel d, XModel d⟯ {y // g y = a},
      ∃ (W : Type) (tW : TopologicalSpace W),
        letI := tW
        ∃ cW : ChartedSpace (I → ℝ) W,
          letI := cW
          ∃ mW : IsManifold (J (I → ℝ)) ∞ W,
            letI := mW
            T2Space W ∧ SigmaCompactSpace W ∧
            ∃ (F : W → ℝ) (P : OpenPartialHomeomorph M W) (Q : OpenPartialHomeomorph N W),
              ContMDiff (J (I → ℝ)) R ∞ F ∧
              ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ P P.source ∧
              ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ P.symm P.target ∧
              ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ Q Q.source ∧
              ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ Q.symm Q.target ∧
              P.source = f ⁻¹' Iio u ∧ P.target = F ⁻¹' Iio u ∧
              Q.source = g ⁻¹' Ioi l ∧ Q.target = F ⁻¹' Ioi l ∧
              (∀ x ∈ P.source, F (P x) = f x) ∧ (∀ y ∈ Q.source, F (Q y) = g y) ∧
              (∀ x : {x // f x = a}, P x.val = Q (D x).val) ∧
              {z | mfderiv (J (I → ℝ)) R F z = 0} =
                P '' {x | x ∈ P.source ∧ mfderiv (J (I → ℝ)) R f x = 0} ∪
                Q '' {y | y ∈ Q.source ∧ mfderiv (J (I → ℝ)) R g y = 0} ∧
              (∀ lo hi, IsCompact (f ⁻¹' Icc lo (min hi a)) → IsCompact (g ⁻¹' Icc (max lo a) hi) →
                IsCompact (F ⁻¹' Icc lo hi)) ∧
              let A' := openChartPushforwardField (D := I → ℝ) (E := I → ℝ) P A.field
              let B' := openChartPushforwardField (D := I → ℝ) (E := I → ℝ) Q B.field
              ∃ H : CompactGradientLikeFlow (D := I → ℝ) F,
                (∀ z, F z ≤ b → H.field z = A' z) ∧ (∀ z, c ≤ F z → H.field z = B' z) ∧
                (∀ z, F z ∈ Ioo l u →
                  let s (z : W) : ℝ := mfderiv (J (I → ℝ)) R F z (H.field z)
                  let sA (z : W) : ℝ := mfderiv (J (I → ℝ)) R F z (A' z)
                  let sB (z : W) : ℝ := mfderiv (J (I → ℝ)) R F z (B' z)
                  0 < s z ∧ (s z)⁻¹ • H.field z = (sA z)⁻¹ • A' z ∧
                    (s z)⁻¹ • H.field z = (sB z)⁻¹ • B' z) ∧
                (∀ (p : M), f p < b → ∀ x : {x // f x = a},
                  (Tendsto (fun t => H.flow (P x.val, t)) atBot (𝓝 (P p))) ↔
                    Tendsto (fun t => A.flow (x.val, t)) atBot (𝓝 p)) ∧
                ∀ (q : N), c < g q → ∀ x : {x // f x = a},
                  (Tendsto (fun t => H.flow (P x.val, t)) atTop (𝓝 (Q q))) ↔
                    Tendsto (fun t => B.flow ((D x).val, t)) atTop (𝓝 q) := by
  let := A₀.chartedSpace
  let := B₀.chartedSpace
  intro D
  have ha : a ∈ Ioo l u := ⟨hl.trans hba, hac.trans hu⟩
  obtain ⟨e, hES, hET, he, hei, hEq, hMark, hNorm⟩ :=
    exists_regularFlowCollarTransition f g hf hg A B ha A₀ B₀ hK hL hPosA hPosB x₀ D
  obtain ⟨W, tW, cW, mW, hHaus, hSigma, F, P, Q, hF, hP, hPi, hQ, hQi, hPS, hPT, hQS, hQT,
    hPf, hQg, hTrack, hCrit, hCompact⟩ :=
    exists_heightSplice_of_ambient_transition f g hf hg ha x₀ e he hei hES hET hEq
  let := tW
  let := cW
  let := mW
  let : T2Space W := hHaus
  let : SigmaCompactSpace W := hSigma
  let A' := openChartPushforwardField (D := I → ℝ) (E := I → ℝ) P A.field
  let B' := openChartPushforwardField (D := I → ℝ) (E := I → ℝ) Q B.field
  let s₀ (z : W) : ℝ := mfderiv (J (I → ℝ)) R F z (A' z)
  let s₁ (z : W) : ℝ := mfderiv (J (I → ℝ)) R F z (B' z)
  have hAgree (z : W) (hz : F z ∈ Ioo l u) : (s₀ z)⁻¹ • A' z = (s₁ z)⁻¹ • B' z := by
    have hzP : z ∈ P.target := hPT.symm ▸ (show z ∈ F ⁻¹' Iio u from hz.2)
    let x := P.symm z
    have hxP : x ∈ P.source := P.map_target hzP
    have hPz : P x = z := P.right_inv hzP
    have hFx : f x = F z := (hPf x hxP).symm.trans (congrArg F hPz)
    have hxCollar : x ∈ f ⁻¹' Ioo l u := by
      change f x ∈ Ioo l u
      rwa [hFx]
    have hxE : x ∈ e.source := hES.symm ▸ hxCollar
    have hyQ : e x ∈ Q.source := hQS.symm ▸ (show e x ∈ g ⁻¹' Ioi l from
      hz.1.trans_eq ((hEq x hxE).trans hFx).symm)
    have hQz : Q (e x) = z := (hTrack x hxE).symm.trans hPz
    have hZQ : Q.symm z = e x := hQz ▸ Q.left_inv hyQ
    have hD := mfderiv_comp x ((hQ.contMDiffAt (Q.open_source.mem_nhds hyQ)).mdifferentiableAt (by simp))
      ((he.contMDiffAt (e.open_source.mem_nhds hxE)).mdifferentiableAt (by simp))
    have hNear : Q ∘ e =ᶠ[𝓝 x] P := (e.open_source.eventually_mem hxE).mono (fun w hw => (hTrack w hw).symm)
    rw [hNear.mfderiv_eq] at hD
    let vA : ℝ := mfderiv (J (I → ℝ)) R f x (A.field x)
    let vB : ℝ := mfderiv (J (I → ℝ)) R g (e x) (B.field (e x))
    have hσ₀ : s₀ z = vA := by
      have h := openChartPushforwardField_heightSlope P hP hF hPf A.field hxP
      rwa [hPz] at h
    have hσ₁ : s₁ z = vB := by
      have h := openChartPushforwardField_heightSlope Q hQ hF hQg B.field hyQ
      rwa [hQz] at h
    have hPField : A' z = mfderiv (J (I → ℝ)) (J (I → ℝ)) P x (A.field x) := rfl
    have hQField : B' z = mfderiv (J (I → ℝ)) (J (I → ℝ)) Q (e x) (B.field (e x)) := by
      dsimp [B', openChartPushforwardField]
      rw [hZQ]
    let DP : (I → ℝ) →L[ℝ] (I → ℝ) := mfderiv (J (I → ℝ)) (J (I → ℝ)) P x
    let DQ : (I → ℝ) →L[ℝ] (I → ℝ) := mfderiv (J (I → ℝ)) (J (I → ℝ)) Q (e x)
    let DE : (I → ℝ) →L[ℝ] (I → ℝ) := mfderiv (J (I → ℝ)) (J (I → ℝ)) e x
    have hDP (v : I → ℝ) : DP v = DQ (DE v) := DFunLike.congr_fun hD v
    rw [hσ₀, hσ₁, hPField, hQField]
    let α : I → ℝ := A.field x
    let β : I → ℝ := B.field (e x)
    change vA⁻¹ • DP α = vB⁻¹ • DQ β
    calc
      _ = DP (vA⁻¹ • α) := (map_smul DP _ _).symm
      _ = DQ (DE (vA⁻¹ • α)) := hDP _
      _ = DQ (vB⁻¹ • β) := congrArg DQ (hNorm x hxE)
      _ = _ := map_smul DQ _ _
  obtain ⟨H, hLeft, hRight, hUnit⟩ :=
    exists_spliced_gradientLikeFlow f g F hf.continuous hg.continuous hF A B P Q hP hPi hQ hQi
      hl (hba.trans hac) hu hPS hPT hQS hQT hPf hQg hPosA hPosB hAgree
  have hMarked (x : {x // f x = a}) : P x.val = Q (D x).val := by
    have hx' : x.val ∈ f ⁻¹' Ioo l u := by
      change f x.val ∈ Ioo l u
      rwa [x.property]
    have hx : x.val ∈ e.source := hES.symm ▸ hx'
    exact (hTrack x.val hx).trans (congrArg Q (hMark x))
  have hBand : IsCompact (F ⁻¹' Icc l u) := by
    apply hCompact l u
    · exact hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
        (preimage_mono (Icc_subset_Icc le_rfl (min_le_left _ _)))
    · exact hL.of_isClosed_subset (isClosed_Icc.preimage hg.continuous)
        (preimage_mono (Icc_subset_Icc (le_max_left _ _) le_rfl))
  have hPos (z : W) (hz : F z ∈ Icc l u) : (0 : ℝ) < mfderiv (J (I → ℝ)) R F z (H.field z) := by
    by_cases h₀ : F z = l
    · have hzI : z ∈ F ⁻¹' Iio u := by
        change F z < u
        rw [h₀]
        exact ha.1.trans ha.2
      have hzP : z ∈ P.target := hPT.symm ▸ hzI
      have hzS := P.map_target hzP
      have hValue : f (P.symm z) = F z := (hPf _ hzS).symm.trans (congrArg F (P.right_inv hzP))
      have hSlope := openChartPushforwardField_heightSlope P hP hF hPf A.field hzS
      rw [P.right_inv hzP] at hSlope
      rw [hLeft z (h₀.symm ▸ hl.le), hSlope]
      exact hPosA _ (hValue.symm ▸ hz)
    · by_cases h₁ : F z = u
      · have hzI : z ∈ F ⁻¹' Ioi l := by
          change l < F z
          rw [h₁]
          exact ha.1.trans ha.2
        have hzQ : z ∈ Q.target := hQT.symm ▸ hzI
        have hzS := Q.map_target hzQ
        have hValue : g (Q.symm z) = F z := (hQg _ hzS).symm.trans (congrArg F (Q.right_inv hzQ))
        have hSlope := openChartPushforwardField_heightSlope Q hQ hF hQg B.field hzS
        rw [Q.right_inv hzQ] at hSlope
        rw [hRight z (h₁.symm ▸ hu.le), hSlope]
        exact hPosB _ (hValue.symm ▸ hz)
      · exact (hUnit z ⟨lt_of_le_of_ne hz.1 (Ne.symm h₀), lt_of_le_of_ne hz.2 h₁⟩).1
  have hSp (x : M) (hx : f x < b) : x ∈ P.source :=
    hPS.symm ▸ (show x ∈ f ⁻¹' Iio u from hx.trans (hba.trans (hac.trans hu)))
  have hSq (y : N) (hy : c < g y) : y ∈ Q.source :=
    hQS.symm ▸ (show y ∈ g ⁻¹' Ioi l from (hl.trans (hba.trans hac)).trans hy)
  have hLeftMatch (x : M) (hx : f x < b) : H.field (P x) = A' (P x) :=
    hLeft (P x) ((hPf x (hSp x hx)).trans_le hx.le)
  have hRightMatch (y : N) (hy : c < g y) : H.field (Q y) = B' (Q y) :=
    hRight (Q y) (hy.le.trans_eq (hQg y (hSq y hy)).symm)
  refine ⟨W, tW, cW, mW, hHaus, hSigma, F, P, Q, hF, hP, hPi, hQ, hQi, hPS, hPT, hQS, hQT,
    hPf, hQg, hMarked, hCrit, hCompact, H, hLeft, hRight, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨(hUnit z hz).1, (hUnit z hz).2, (hUnit z hz).2.trans (hAgree z hz)⟩
  · intro p hp x
    let t := (l + b) / 2
    have ht : t ∈ Ioo l u := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith [ha.2, hba]⟩
    have htb : t < b := by dsimp [t]; linarith
    exact tendsto_splicedFlow_iff_native_at_marked_level f F hf hF A H P hP hPi ha ht
      (fun y hy => hPS.symm ▸ (show y ∈ f ⁻¹' Iio u from hy.2))
      (fun y hy => hPT.symm ▸ (show y ∈ F ⁻¹' Iio u from hy.2))
      hPf hK hBand hPosA hPos A₀ x p atBot
      (fun s => tendsto_atBot_add_const_left atBot s tendsto_id)
      (fun y hy => tendsto_splicedFlow_atBot_iff_native_below_cut hf A H P hP hSp hLeftMatch
        (hy.trans_lt htb) (hSp p hp)) (fun z hz => (hUnit z hz).2)
  · intro q hq x
    rw [hMarked]
    let t := (c + u) / 2
    have ht : t ∈ Ioo l u := ⟨by dsimp [t]; linarith [ha.1, hac], by dsimp [t]; linarith⟩
    have hct : c < t := by dsimp [t]; linarith
    exact tendsto_splicedFlow_iff_native_at_marked_level g F hg hF B H Q hQ hQi ha ht
      (fun y hy => hQS.symm ▸ (show y ∈ g ⁻¹' Ioi l from hy.1))
      (fun y hy => hQT.symm ▸ (show y ∈ F ⁻¹' Ioi l from hy.1))
      hQg hL hBand hPosB hPos B₀ (D x) q atTop
      (fun s => tendsto_atTop_add_const_left atTop s tendsto_id)
      (fun y hy => tendsto_splicedFlow_atTop_iff_native_above_cut hg B H Q hQ hSq hRightMatch
        (hct.trans_eq hy.symm) (hSq q hq)) (fun z hz => (hUnit z hz).2.trans (hAgree z hz))

end

end Uniruledness.AbelianCover
