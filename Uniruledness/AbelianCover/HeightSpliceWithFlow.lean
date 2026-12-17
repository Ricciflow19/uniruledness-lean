import Uniruledness.AbelianCover.HeightSpliceAmbientCharts
import Uniruledness.AbelianCover.RegularFlowCollarTransition
import Uniruledness.AbelianCover.SplicedGradientLikeField

/-! A marked regular splice of two specified height flows extends
the original dynamics on either side of the common collar. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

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
                ∀ z, F z ∈ Ioo l u →
                  let s (z : W) : ℝ := mfderiv (J (I → ℝ)) R F z (H.field z)
                  let sA (z : W) : ℝ := mfderiv (J (I → ℝ)) R F z (A' z)
                  let sB (z : W) : ℝ := mfderiv (J (I → ℝ)) R F z (B' z)
                  0 < s z ∧ (s z)⁻¹ • H.field z = (sA z)⁻¹ • A' z ∧
                    (s z)⁻¹ • H.field z = (sB z)⁻¹ • B' z := by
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
  refine ⟨W, tW, cW, mW, hHaus, hSigma, F, P, Q, hF, hP, hPi, hQ, hQi, hPS, hPT, hQS, hQT,
    hPf, hQg, ?_, hCrit, hCompact, H, hLeft, hRight, ?_⟩
  · intro x
    have hx' : x.val ∈ f ⁻¹' Ioo l u := by
      change f x.val ∈ Ioo l u
      rwa [x.property]
    have hx : x.val ∈ e.source := hES.symm ▸ hx' 
    exact (hTrack x.val hx).trans (congrArg Q (hMark x))
  · intro z hz
    exact ⟨(hUnit z hz).1, (hUnit z hz).2, (hUnit z hz).2.trans (hAgree z hz)⟩

end

end Uniruledness.AbelianCover
