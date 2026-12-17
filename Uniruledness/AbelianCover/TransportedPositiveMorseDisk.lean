import Uniruledness.AbelianCover.TransportedNegativeMorseDisk

/-! Reverse the height and the flow to transport a positive Morse disk
through a compact regular band above the critical point. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ

variable {D M E V : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold (J D) ∞ M] [T2Space M]

omit [FiniteDimensional ℝ D] [IsManifold (J D) ∞ M] [T2Space M] in
private theorem neg_time_isMIntegralCurve
    {W : ∀ x : M, TangentSpace (J D) x} {γ : ℝ → M} (hγ : IsMIntegralCurve γ W) :
    IsMIntegralCurve (fun t => γ (-t)) (fun x => -W x) := by
  intro t
  have hTime := ((hasDerivAt_id t).neg).hasFDerivAt.hasMFDerivAt
  apply ((hγ (-t)).comp t hTime).congr_mfderiv
  let v : D := W (γ (-t))
  change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).comp
    (ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ)) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-v)
  apply ContinuousLinearMap.ext_ring
  simp [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply]

set_option maxHeartbeats 4200000 in
/-- The transported positive disk retains the original Morse chart
near its center, and each of its rays follows the original flow. -/
theorem exists_transported_quadratic_positive_morse_disk_in_compact_band
    (f : M → ℝ) (hf : ContMDiff (J D) R ∞ f)
    (W : ∀ y : M, TangentSpace (J D) y)
    (hW : ContMDiff (J D) ((J D).prod (J D)) ∞ (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((J D).prod R) (J D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := J D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (J D) R f y (W y))
    {p : M} {d k : ℝ} (hCompact : IsCompact (f ⁻¹' Icc (f p) d))
    (hpk : f p < k) (hkd : k < d)
    (hPos : ∀ y, f y ∈ Ioo (f p) d → (0 : ℝ) < mfderiv (J D) R f y (W y))
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (J D) (J (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (J (E × V)) (J D) ∞ c.symm c.target)
    (h₀ : c p = 0) (hHeight : ∀ y ∈ c.source, f y = f p + quadraticMorseFunction (c y))
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hUS : U ⊆ c.source)
    (hMatch : ∀ y ∈ U, W y = morseChartGradientField c y) :
    ∃ ρ > 0, ∃ T : OpenPartialHomeomorph (E × V) M,
      closedBall (0 : E) ρ ×ˢ closedBall (0 : V) (Real.sqrt (k - f p)) ⊆ T.source ∧
      ContMDiffOn (J (E × V)) (J D) ∞ T T.source ∧
      ContMDiffOn (J D) (J (E × V)) ∞ T.symm T.target ∧
      T 0 = p ∧ (∀ z ∈ T.source, f (T z) = quadraticMorseHeight (f p) z) ∧
      (T : E × V → M) =ᶠ[𝓝 0] c.symm ∧
      ∀ v : V, ((0 : E), v) ∈ T.source → v ≠ 0 →
        ∃ (a : ℝ), 0 < a ∧ ((0 : E), a • v) ∈ c.target ∧ c.symm (0, a • v) ∈ U ∧
          ∃ t, T (0, v) = Φ (c.symm (0, a • v), t) := by
  let f' (y : M) := -f y
  let W' (y : M) : TangentSpace (J D) y := -W y
  let Φ' (z : M × ℝ) := Φ (z.1, -z.2)
  have hW' : ContMDiff (J D) ((J D).prod (J D)) ∞ (fun y => TotalSpace.mk' D y (W' y)) := hW.neg_section
  have hΦ' : ContMDiff ((J D).prod R) (J D) ∞ Φ' :=
    hΦ.comp (contMDiff_fst.prodMk contMDiff_snd.neg)
  have hZero' (y : M) : Φ' (y, 0) = y := by simpa [Φ'] using hZero y
  have hFlow' (y : M) : IsMIntegralCurve (I := J D) (fun t => Φ' (y, t)) W' :=
    neg_time_isMIntegralCurve (hFlow y)
  have hAdd' (y : M) (s t : ℝ) : Φ' (y, s + t) = Φ' (Φ' (y, s), t) := by
    simpa [Φ', neg_add_rev, add_comm] using hAdd y (-s) (-t)
  have hSlope (y : M) : mfderiv (J D) R f' y (W' y) = mfderiv (J D) R f y (W y) := by
    have he : mfderiv (J D) R f' y = -mfderiv (J D) R f y := mfderiv_neg
    change ((mfderiv (J D) R f' y : D →L[ℝ] ℝ) (-W y)) = (mfderiv (J D) R f y) (W y)
    rw [he]
    change -((mfderiv (J D) R f y : D →L[ℝ] ℝ) (-W y)) = (mfderiv (J D) R f y) (W y)
    rw [map_neg, neg_neg]
  have hBand : f' ⁻¹' Icc (-d) (f' p) = f ⁻¹' Icc (f p) d := by
    ext y
    change (-d ≤ -f y ∧ -f y ≤ -f p) ↔ (f p ≤ f y ∧ f y ≤ d)
    simp [and_comm]
  let e := (ContinuousLinearEquiv.prodComm ℝ E V)
  let S := e.toHomeomorph.toOpenPartialHomeomorph
  let c' := c.trans S
  have hS : ContMDiff (J (E × V)) (J (V × E)) ∞ S := e.toContinuousLinearMap.contDiff.contMDiff
  have hSi : ContMDiff (J (V × E)) (J (E × V)) ∞ S.symm := e.symm.toContinuousLinearMap.contDiff.contMDiff
  have hc' : ContMDiffOn (J D) (J (V × E)) ∞ c' c'.source :=
    hS.comp_contMDiffOn (hc.mono inter_subset_left)
  have hc'i : ContMDiffOn (J (V × E)) (J D) ∞ c'.symm c'.target :=
    hci.comp hSi.contMDiffOn inter_subset_right
  have hSource : c'.source = c.source := by simp [c', S]
  have hHeight' (y : M) (hy : y ∈ c'.source) : f' y = f' p + quadraticMorseFunction (c' y) := by
    have he := hHeight y (hSource ▸ hy)
    change -f y = -f p + (‖(c y).1‖ ^ 2 - ‖(c y).2‖ ^ 2)
    rw [quadraticMorseFunction] at he
    linarith
  have hMatch' (y : M) (hy : y ∈ U) : W' y = morseChartGradientField c' y := by
    have hSrc := hUS hy
    have hyC := c.map_source hSrc
    have hEq : S.symm (c' y) = c y := rfl
    have hciAt : MDifferentiableAt (J (E × V)) (J D) c.symm (S.symm (c' y)) :=
      (hci.contMDiffAt (c.open_target.mem_nhds (hEq.symm ▸ hyC))).mdifferentiableAt (by simp)
    have hSwap : mfderiv (J (V × E)) (J (E × V)) S.symm (c' y) = e.symm.toContinuousLinearMap :=
      e.symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.mfderiv
    change -W y = mfderiv (J (V × E)) (J D) (c.symm ∘ S.symm) (c' y)
      (quadraticMorseGradientField (c' y))
    rw [mfderiv_comp _ hciAt (hSi.mdifferentiableAt (by simp)), hSwap]
    change -W y = mfderiv (J (E × V)) (J D) c.symm (S.symm (c' y))
      (e.symm (quadraticMorseGradientField (c' y)))
    have hQuadratic : e.symm (quadraticMorseGradientField (c' y)) =
        -quadraticMorseGradientField (c y) := by
      change ((c y).1, -(c y).2) = (-(-((c y).1)), -(c y).2)
      rw [neg_neg]
    rw [hEq, hQuadratic]
    let L : (E × V) →L[ℝ] D := mfderiv (J (E × V)) (J D) c.symm (c y)
    change -(W y : D) = L (-quadraticMorseGradientField (c y))
    rw [map_neg, hMatch y hy]
    rfl
  obtain ⟨ρ, hρ, T', hDom, hT', hT'i, hp', hTH, hGerm, _, hRay⟩ :=
    exists_transported_quadratic_negative_morse_disk_in_compact_band f' hf.neg W' hW' Φ' hΦ'
      hZero' hFlow' hAdd' (fun y => (hSlope y).symm ▸ hNonneg y) (hBand.symm ▸ hCompact)
      (neg_lt_neg hkd) (neg_lt_neg hpk) (fun y hy => (hSlope y).symm ▸ hPos y
        ⟨neg_lt_neg_iff.mp hy.2, neg_lt_neg_iff.mp hy.1⟩)
      c' hc' hc'i (by change e (c p) = 0; rw [h₀, map_zero]) hHeight' hU hpU
      (hSource.symm ▸ hUS) hMatch'
  let T := S.trans T'
  have hT : ContMDiffOn (J (E × V)) (J D) ∞ T T.source :=
    hT'.comp hS.contMDiffOn inter_subset_right
  have hTi : ContMDiffOn (J D) (J (E × V)) ∞ T.symm T.target :=
    hSi.comp_contMDiffOn (hT'i.mono inter_subset_left)
  refine ⟨ρ, hρ, T, ?_, hT, hTi, hp', ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨mem_univ _, hDom ?_⟩
    change (y, x) ∈ closedBall (0 : V) (Real.sqrt (-f p - -k)) ×ˢ closedBall (0 : E) ρ
    rw [neg_sub_neg]
    exact ⟨hy, hx⟩
  · intro z hz
    have he := hTH (S z) hz.2
    change -f (T z) = -f p + (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2) at he
    change f (T z) = f p + (‖z.2‖ ^ 2 - ‖z.1‖ ^ 2)
    linarith
  · have hCont : Tendsto (fun z : E × V => S z) (𝓝 0) (𝓝 0) := by
      change Tendsto e (𝓝 (0 : E × V)) (𝓝 (0 : V × E))
      rw [← e.map_zero]
      exact e.continuous.continuousAt
    exact hCont.eventually hGerm
  · intro v hv hne
    obtain ⟨a, ha, hTarget, hIn, t, hOrbit⟩ := hRay v hv.2 hne
    exact ⟨a, ha, hTarget.2, hIn, -t, hOrbit⟩

end

end Uniruledness.AbelianCover
