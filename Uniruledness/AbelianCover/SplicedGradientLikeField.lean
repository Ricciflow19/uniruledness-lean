import Uniruledness.AbelianCover.SmoothOpenChartVectorField
import Uniruledness.AbelianCover.FiniteMorseFlowConnectionElimination
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Blend gradient-like fields across an identified regular collar.
Matching unit-height directions keep the complete regular tracks. -/

namespace Uniruledness.AbelianCover

open Bundle Function Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {E M N W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (J E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold (J E) ∞ N]
  [TopologicalSpace W] [ChartedSpace E W] [IsManifold (J E) ∞ W]
  [T2Space W] [SigmaCompactSpace W]

set_option maxHeartbeats 15200000 in
omit [SigmaCompactSpace W] in
/-- Use the original fields outside the overlap and interpolate inside it.
If the two transported unit-height directions agree, the interpolated
flow follows those same regular tracks. -/
theorem exists_spliced_gradientLikeFlow
    (f : M → ℝ) (g : N → ℝ) (F : W → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hF : ContMDiff (J E) R ∞ F)
    (A : CompactGradientLikeFlow (D := E) f) (B : CompactGradientLikeFlow (D := E) g)
    (P : OpenPartialHomeomorph M W) (Q : OpenPartialHomeomorph N W)
    (hP : ContMDiffOn (J E) (J E) ∞ P P.source)
    (hPi : ContMDiffOn (J E) (J E) ∞ P.symm P.target)
    (hQ : ContMDiffOn (J E) (J E) ∞ Q Q.source)
    (hQi : ContMDiffOn (J E) (J E) ∞ Q.symm Q.target)
    {l b c u : ℝ} (hl : l < b) (hbc : b < c) (hu : c < u)
    (hPS : P.source = f ⁻¹' Iio u) (hPT : P.target = F ⁻¹' Iio u)
    (hQS : Q.source = g ⁻¹' Ioi l) (hQT : Q.target = F ⁻¹' Ioi l)
    (hPf : ∀ x ∈ P.source, F (P x) = f x) (hQg : ∀ y ∈ Q.source, F (Q y) = g y)
    (hA : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (J E) R f x (A.field x))
    (hB : ∀ y, g y ∈ Icc l u → (0 : ℝ) < mfderiv (J E) R g y (B.field y)) :
    let A₀ := openChartPushforwardField (D := E) (E := E) P A.field
    let B₀ := openChartPushforwardField (D := E) (E := E) Q B.field
    let sA (z : W) : ℝ := mfderiv (J E) R F z (A₀ z)
    let sB (z : W) : ℝ := mfderiv (J E) R F z (B₀ z)
    ∀ (_hAgree : ∀ z, F z ∈ Ioo l u → (sA z)⁻¹ • A₀ z = (sB z)⁻¹ • B₀ z),
      ∃ H : CompactGradientLikeFlow (D := E) F,
        (∀ z, F z ≤ b → H.field z = A₀ z) ∧ (∀ z, c ≤ F z → H.field z = B₀ z) ∧
        ∀ z, F z ∈ Ioo l u →
          let s : ℝ := mfderiv (J E) R F z (H.field z)
          0 < s ∧ s⁻¹ • H.field z = (sA z)⁻¹ • A₀ z := by
  intro A₀ B₀ sA sB hAgree
  let θ (z : W) := Real.smoothTransition ((F z - b) / (c - b))
  have hθ : ContMDiff (J E) R ∞ θ :=
    Real.smoothTransition.contDiff.contMDiff.comp ((hF.sub contMDiff_const).div_const _)
  have hθ₀ (z : W) (hz : F z ≤ b) : θ z = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (sub_nonneg.mpr hbc.le))
  have hθ₁ (z : W) (hz : c ≤ F z) : θ z = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hbc)).mpr (by linarith))
  have hθLow (z : W) : 0 ≤ θ z := Real.smoothTransition.nonneg _
  have hθHigh (z : W) : θ z ≤ 1 := Real.smoothTransition.le_one _
  let L₀ := f ⁻¹' Iic c
  let O₀ := F ⁻¹' Ioi c
  have hL₀ : IsClosed L₀ := isClosed_Iic.preimage hf
  have hL₀P : L₀ ⊆ P.source := fun x hx => hPS.symm ▸ (show x ∈ f ⁻¹' Iio u from hx.trans_lt hu)
  have hCover₀ : P.target ∪ O₀ = univ := by
    refine eq_univ_of_forall fun z => ?_
    rw [hPT]
    exact (lt_or_ge (F z) u).imp id (fun h => hu.trans_le h)
  have hSub₀ (z : W) (hz : z ∈ P.target) (h : 1 - θ z ≠ 0) : P.symm z ∈ L₀ := by
    have hVal := (congrArg F (P.right_inv hz)).symm.trans (hPf _ (P.map_target hz))
    change f (P.symm z) ≤ c
    rw [← hVal]
    exact le_of_not_gt (fun hgt => h (by rw [hθ₁ z hgt.le, sub_self]))
  let L₁ := g ⁻¹' Ici b
  let O₁ := F ⁻¹' Iio b
  have hL₁ : IsClosed L₁ := isClosed_Ici.preimage hg
  have hL₁Q : L₁ ⊆ Q.source := fun y hy => hQS.symm ▸ (show y ∈ g ⁻¹' Ioi l from hl.trans_le hy)
  have hCover₁ : Q.target ∪ O₁ = univ := by
    refine eq_univ_of_forall fun z => ?_
    rw [hQT]
    exact (lt_or_ge l (F z)).imp id (fun h => h.trans_lt hl)
  have hSub₁ (z : W) (hz : z ∈ Q.target) (h : θ z ≠ 0) : Q.symm z ∈ L₁ := by
    have hVal := (congrArg F (Q.right_inv hz)).symm.trans (hQg _ (Q.map_target hz))
    change b ≤ g (Q.symm z)
    rw [← hVal]
    exact le_of_not_gt (fun hlt => h (hθ₀ z hlt.le))
  obtain ⟨hK₀, hV₀, hOff₀⟩ := smooth_weighted_openChartPushforward P hP hPi A.field A.smooth_field
    A.compact_support hL₀ hL₀P A.zero_off_support (fun z => 1 - θ z) (contMDiff_const.sub hθ)
    O₀ (isOpen_Ioi.preimage hF.continuous) hCover₀ (fun z hz => by rw [hθ₁ z hz.le, sub_self]) hSub₀
  obtain ⟨hK₁, hV₁, hOff₁⟩ := smooth_weighted_openChartPushforward Q hQ hQi B.field B.smooth_field
    B.compact_support hL₁ hL₁Q B.zero_off_support θ hθ
    O₁ (isOpen_Iio.preimage hF.continuous) hCover₁ (fun z hz => hθ₀ z hz.le) hSub₁
  let C := P '' (A.support ∩ L₀) ∪ Q '' (B.support ∩ L₁)
  let V (z : W) : TangentSpace (J E) z := (1 - θ z) • A₀ z + θ z • B₀ z
  have hC : IsCompact C := hK₀.union hK₁
  have hV : ContMDiff (J E) ((J E).prod (J E)) ∞ (fun z => TotalSpace.mk' E z (V z)) :=
    contMDiff_add_tangentSections _ _ hV₀ hV₁
  have hOff (z : W) (hz : z ∉ C) : V z = 0 := by
    change (1 - θ z) • A₀ z + θ z • B₀ z = 0
    have hZ₀ : (1 - θ z) • A₀ z = 0 := hOff₀ z (fun h => hz (Or.inl h))
    have hZ₁ : θ z • B₀ z = 0 := hOff₁ z (fun h => hz (Or.inr h))
    rw [hZ₀, hZ₁, add_zero]
  let s (z : W) : ℝ := mfderiv (J E) R F z (V z)
  have hs (z : W) : s z = (1 - θ z) * sA z + θ z * sB z := by
    dsimp [s, sA, sB, V]
    rw [map_add, map_smul, map_smul]
    rfl
  have hSlope₀ (z : W) (hz : z ∈ P.target) :
      sA z = mfderiv (J E) R f (P.symm z) (A.field (P.symm z)) := by
    have h := openChartPushforwardField_heightSlope P hP hF hPf A.field (P.map_target hz)
    rwa [P.right_inv hz] at h
  have hSlope₁ (z : W) (hz : z ∈ Q.target) :
      sB z = mfderiv (J E) R g (Q.symm z) (B.field (Q.symm z)) := by
    have h := openChartPushforwardField_heightSlope Q hQ hF hQg B.field (Q.map_target hz)
    rwa [Q.right_inv hz] at h
  have hLeft (z : W) (hz : F z ≤ b) : V z = A₀ z := by
    dsimp [V]
    rw [hθ₀ z hz, sub_zero, one_smul, zero_smul, add_zero]
  have hRight (z : W) (hz : c ≤ F z) : V z = B₀ z := by
    dsimp [V]
    rw [hθ₁ z hz, sub_self, zero_smul, one_smul, zero_add]
  have hPos (z : W) (hz : F z ∈ Ioo l u) :
      0 < sA z ∧ 0 < sB z := by
    have hzA : z ∈ P.target := hPT.symm ▸ (show z ∈ F ⁻¹' Iio u from hz.2)
    have hzB : z ∈ Q.target := hQT.symm ▸ (show z ∈ F ⁻¹' Ioi l from hz.1)
    rw [hSlope₀ z hzA, hSlope₁ z hzB]
    have hpf := (hPf _ (P.map_target hzA)).symm.trans (congrArg F (P.right_inv hzA))
    have hqg := (hQg _ (Q.map_target hzB)).symm.trans (congrArg F (Q.right_inv hzB))
    exact ⟨hA _ (hpf ▸ Ioo_subset_Icc_self hz), hB _ (hqg ▸ Ioo_subset_Icc_self hz)⟩
  have hStrict (z : W) (hz : F z ∈ Ioo l u) : 0 < s z := by
    obtain ⟨h₀, h₁⟩ := hPos z hz
    rw [hs]
    by_cases h : θ z = 0
    · simpa [h] using h₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hθHigh z)) h₀.le)
        (mul_pos (lt_of_le_of_ne (hθLow z) (Ne.symm h)) h₁)
  have hNonneg (z : W) : (0 : ℝ) ≤ s z := by
    by_cases h₀ : F z ≤ b
    · have hzA : z ∈ P.target := hPT.symm ▸ (show z ∈ F ⁻¹' Iio u from h₀.trans_lt (hbc.trans hu))
      calc
        (0 : ℝ) ≤ sA z := (hSlope₀ z hzA).symm ▸ A.nonnegative_height (P.symm z)
        _ = s z := congrArg (mfderiv (J E) R F z) (hLeft z h₀).symm
    · by_cases h₁ : c ≤ F z
      · have hzB : z ∈ Q.target := hQT.symm ▸ (show z ∈ F ⁻¹' Ioi l from (hl.trans hbc).trans_le h₁)
        calc
          (0 : ℝ) ≤ sB z := (hSlope₁ z hzB).symm ▸ B.nonnegative_height (Q.symm z)
          _ = s z := congrArg (mfderiv (J E) R F z) (hRight z h₁).symm
      · exact (hStrict z ⟨hl.trans (lt_of_not_ge h₀), (lt_of_not_ge h₁).trans hu⟩).le
  obtain ⟨Φ, hΦ, hZero, hFlow, hAdd⟩ := exists_smooth_manifoldFlow_of_compact_support V hV hC hOff
  let H : CompactGradientLikeFlow (D := E) F :=
    ⟨V, Φ, C, hC, hOff, hV, hΦ, hZero, hFlow, hAdd, hNonneg⟩
  refine ⟨H, hLeft, hRight, ?_⟩
  intro z hz
  change 0 < s z ∧ (s z)⁻¹ • V z = (sA z)⁻¹ • A₀ z
  obtain ⟨h₀, h₁⟩ := hPos z hz
  let v : TangentSpace (J E) z := (sA z)⁻¹ • A₀ z
  have hVA : A₀ z = sA z • v := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ h₀.ne', one_smul]
  have hVB : B₀ z = sB z • v := by
    dsimp [v]
    rw [hAgree z hz, smul_smul, mul_inv_cancel₀ h₁.ne', one_smul]
  have hV' : V z = s z • v := by
    change (1 - θ z) • A₀ z + θ z • B₀ z = _
    calc
      _ = (1 - θ z) • (sA z • v) + θ z • (sB z • v) :=
        congrArg₂ (· + ·) (congrArg ((1 - θ z) • ·) hVA) (congrArg (θ z • ·) hVB)
      _ = ((1 - θ z) * sA z + θ z * sB z) • v :=
        (congrArg₂ (· + ·) (smul_smul _ _ v) (smul_smul _ _ v)).trans (add_smul _ _ v).symm
      _ = s z • v := congrArg (fun k : ℝ => k • v) (hs z).symm
  exact ⟨hStrict z hz, by rw [hV', smul_smul, inv_mul_cancel₀ (hStrict z hz).ne', one_smul]⟩

end

end Uniruledness.AbelianCover
