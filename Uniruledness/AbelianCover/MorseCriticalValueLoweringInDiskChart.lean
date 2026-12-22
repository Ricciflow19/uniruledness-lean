import Uniruledness.AbelianCover.CompactChartHeightPerturbation
import Uniruledness.AbelianCover.QuadraticMorseGradientFlow
import Uniruledness.AbelianCover.SmoothLoweringMorseHeight
import Uniruledness.AbelianCover.ManifoldModelCoordinateDerivatives

/-! Lower one Morse critical value using a disk chart that
covers the descending radius needed by the perturbation.
The transverse radius in the positive direction is arbitrary. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E V D : Type*} {M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ

set_option maxHeartbeats 5400000 in
/-- Lower the critical value to any height strictly between
the bottom of the descending disk chart and the original
critical value. A compactly supported perturbation preserves
the set of critical points. -/
theorem exists_lower_morse_critical_value_in_disk_chart_with_band_control
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f) (p : M)
    (T : OpenPartialHomeomorph (E × V) M)
    (hT : ContMDiffOn (Model (E × V)) (Model D) ∞ T T.source)
    (hTi : ContMDiffOn (Model D) (Model (E × V)) ∞ T.symm T.target)
    (hp : T 0 = p)
    (hHeight : ∀ z ∈ T.source, f (T z) = f p + quadraticMorseFunction z)
    {c d ρ : ℝ} (hcd : c < d) (hdp : d < f p) (hρ : 0 < ρ)
    (hDomain : closedBall (0 : E) (Real.sqrt (f p - c)) ×ˢ closedBall (0 : V) ρ ⊆ T.source) :
    ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ g p = d ∧ (∀ y, g y ≤ f y) ∧
      (∃ K ⊆ T.target, IsCompact K ∧ EqOn g f Kᶜ ∧
        (∀ y ∈ K, c ≤ g y ∧ f y ≤ f p + ρ ^ 2) ∧
        (∀ y ∈ K, mfderiv (Model D) R f y = 0 → y = p) ∧
        K = T '' (closedBall (0 : E) (Real.sqrt (f p - c)) ×ˢ closedBall (0 : V) ρ)) ∧
      {y | mfderiv (Model D) R g y = 0} = {y | mfderiv (Model D) R f y = 0} ∧
      (∀ y, mfderiv (Model D) R f y = 0 → ∃ a : ℝ, g =ᶠ[𝓝 y] fun x => f x + a) ∧
      ∀ z ∈ T.source, z ≠ 0 →
        0 < fderiv ℝ (g ∘ T) z (quadraticMorseGradientField z) := by
  obtain ⟨θ, hθ, hθZero, hθD, hθValue, hθGerm⟩ := exists_smooth_height_lowering_to_value hcd hdp
  let μ (s : ℝ) := θ (f p - s)
  have hμ : ContDiff ℝ ∞ μ := hθ.comp (contDiff_const.sub contDiff_id)
  have hμD (s : ℝ) : -1 < deriv μ s ∧ deriv μ s ≤ 0 := by
    have h := ((hθ.differentiable (by simp) (f p - s)).hasDerivAt.comp s
      ((hasDerivAt_id s).const_sub (f p))).deriv
    change deriv μ s = deriv θ (f p - s) * -(1 : ℝ) at h
    rw [h, mul_neg_one]
    exact ⟨by linarith [(hθD (f p - s)).2.2], neg_nonpos.mpr (hθD (f p - s)).2.1⟩
  have hNegSupport (s : ℝ) (hs : f p - c ≤ s) : μ s = 0 := hθZero _ (by linarith)
  have hGap : 0 < f p - c := sub_pos.mpr (hcd.trans hdp)
  let κ := (f p - c) / ρ ^ 2
  have hκ : 0 < κ := div_pos hGap (sq_pos_of_pos hρ)
  have hκEq : κ * ρ ^ 2 = f p - c := div_mul_cancel₀ _ (pow_ne_zero 2 hρ.ne')
  let A := closedBall (0 : E) (Real.sqrt (f p - c)) ×ˢ closedBall (0 : V) ρ
  let Δ (z : E × V) := -μ (weightedMorseRadiusSq κ z)
  have hΔ : ContDiff ℝ ∞ Δ := (hμ.comp (contDiff_weightedMorseRadiusSq κ)).neg
  have hΔZero (z : E × V) (hz : z ∉ A) : Δ z = 0 := by
    apply neg_eq_zero.mpr
    apply hNegSupport
    by_contra! he
    change ‖z.1‖ ^ 2 + κ * ‖z.2‖ ^ 2 < f p - c at he
    have hE : ‖z.1‖ ^ 2 ≤ f p - c := by nlinarith [mul_nonneg hκ.le (sq_nonneg ‖z.2‖)]
    have hV : ‖z.2‖ ^ 2 ≤ ρ ^ 2 := by
      by_contra! hv
      nlinarith [mul_lt_mul_of_pos_left hv hκ, sq_nonneg ‖z.1‖]
    exact hz ⟨mem_closedBall_zero_iff.mpr (Real.le_sqrt_of_sq_le hE),
      mem_closedBall_zero_iff.mpr (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hρ.le hV)⟩
  have hA : IsCompact A := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨g, hg, hK, hOff, hLocal⟩ :=
    exists_compact_chart_height_perturbation hf T hTi hA hDomain Δ hΔ hΔZero
  let K := T '' A
  have hKT : K ⊆ T.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact T.map_source (hDomain hz)
  have hCentre : (0 : E × V) ∈ T.source :=
    hDomain ⟨mem_closedBall_self (Real.sqrt_nonneg _), mem_closedBall_self hρ.le⟩
  have hValue : g p = d := by
    rw [← hp, hLocal 0 hCentre, hp]
    simpa [Δ, weightedMorseRadiusSq, μ, sub_eq_add_neg] using hθValue
  have hBelow (y : M) : g y ≤ f y := by
    by_cases hy : y ∈ T.target
    · rw [← T.right_inv hy, hLocal _ (T.map_target hy)]
      exact add_le_of_nonpos_right (neg_nonpos.mpr (hθD _).1)
    · exact (hOff (show y ∈ Kᶜ from fun he => hy (hKT he))).le
  have hModelG (z : E × V) (hz : z ∈ T.source) :
      g (T z) = f p + loweredWeightedQuadraticMorse κ μ z := by
    rw [hLocal z hz, hHeight z hz]
    simp only [Δ, loweredWeightedQuadraticMorse, sub_eq_add_neg, add_assoc]
  have hModelF (z : E × V) (hz : z ∈ T.source) :
      f (T z) = f p + loweredWeightedQuadraticMorse κ (fun _ => 0) z := by
    rw [hHeight z hz, loweredWeightedQuadraticMorse, sub_zero]
  have hBandControl (y : M) (hy : y ∈ K) : c ≤ g y ∧ f y ≤ f p + ρ ^ 2 := by
    obtain ⟨z, hz, rfl⟩ := hy
    have hGapZ : ‖z.1‖ ^ 2 ≤ f p - c := by
      have h := pow_le_pow_left₀ (norm_nonneg z.1) (mem_closedBall_zero_iff.mp hz.1) 2
      rwa [Real.sq_sqrt hGap.le] at h
    have hUpperZ : ‖z.2‖ ^ 2 ≤ ρ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg z.2) (mem_closedBall_zero_iff.mp hz.2) 2
    have hAnti : Antitone μ :=
      antitone_of_deriv_nonpos (hμ.differentiable (by simp)) fun t => (hμD t).2
    have hMono : Monotone (fun t : ℝ => t + μ t) := by
      have hId : Differentiable ℝ (fun t : ℝ => t) := differentiable_id
      have hDiff := hμ.differentiable (by simp)
      refine monotone_of_deriv_nonneg (hId.add hDiff) fun t => ?_
      change 0 ≤ deriv ((fun t : ℝ => t) + μ) t
      rw [deriv_add (hId t) (hDiff t), show deriv (fun t : ℝ => t) t = 1 from deriv_id t]
      linarith [(hμD t).1]
    have hMu : μ (weightedMorseRadiusSq κ z) ≤ μ (‖z.1‖ ^ 2) := by
      apply hAnti
      change ‖z.1‖ ^ 2 ≤ ‖z.1‖ ^ 2 + κ * ‖z.2‖ ^ 2
      exact le_add_of_nonneg_right (mul_nonneg hκ.le (sq_nonneg _))
    have hS := hMono hGapZ
    change ‖z.1‖ ^ 2 + μ (‖z.1‖ ^ 2) ≤ f p - c + μ (f p - c) at hS
    rw [hNegSupport _ le_rfl, add_zero] at hS
    refine ⟨?_, ?_⟩
    · rw [hLocal z (hDomain hz), hHeight z (hDomain hz)]
      change c ≤ f p + (‖z.2‖ ^ 2 - ‖z.1‖ ^ 2) + -μ (weightedMorseRadiusSq κ z)
      linarith [sq_nonneg ‖z.2‖]
    · rw [hHeight z (hDomain hz)]
      change f p + (‖z.2‖ ^ 2 - ‖z.1‖ ^ 2) ≤ f p + ρ ^ 2
      linarith [sq_nonneg ‖z.1‖]
  have hDerivative {j : M → ℝ} {ν : ℝ → ℝ} (hν : ContDiff ℝ ∞ ν)
      (hModel : ∀ z ∈ T.source, j (T z) = f p + loweredWeightedQuadraticMorse κ ν z)
      {z : E × V} (hz : z ∈ T.source) :
      fderiv ℝ (j ∘ T) z = fderiv ℝ (loweredWeightedQuadraticMorse κ ν) z := by
    have hNear : j ∘ T =ᶠ[𝓝 z] fun w => f p + loweredWeightedQuadraticMorse κ ν w :=
      (T.open_source.eventually_mem hz).mono hModel
    exact hNear.fderiv_eq.trans (((contDiff_loweredWeightedQuadraticMorse κ hν).differentiable
      (by simp) z).hasFDerivAt.const_add (f p)).fderiv
  have hDetect {j : M → ℝ} (hj : ContMDiff (Model D) R ∞ j)
      {ν : ℝ → ℝ} (hν : ContDiff ℝ ∞ ν) (hνD : ∀ s, -1 < deriv ν s ∧ deriv ν s ≤ 0)
      (hModel : ∀ z ∈ T.source, j (T z) = f p + loweredWeightedQuadraticMorse κ ν z)
      (z : E × V) (hz : z ∈ T.source) :
      mfderiv (Model D) R j (T z) = 0 ↔ z = 0 := by
    have he := (fderiv_smooth_openChart_eq_zero_iff_mfderiv_eq_zero hj T.symm hTi hT (T.map_source hz))
    change fderiv ℝ (j ∘ T) (T.symm (T z)) = 0 ↔ mfderiv (Model D) R j (T z) = 0 at he
    rw [T.left_inv hz, hDerivative hν hModel hz] at he
    exact he.symm.trans (fderiv_loweredWeightedQuadraticMorse_eq_zero_iff hκ.le
      (hν.differentiable (by simp)) hνD z)
  have hCenterCrit (y : M) (hyT : y ∈ T.target) (hy : mfderiv (Model D) R f y = 0) : y = p := by
    have he := (hDetect hf contDiff_const (fun s => by simp) hModelF _ (T.map_target hyT)).mp
      ((T.right_inv hyT).symm ▸ hy)
    exact (T.right_inv hyT).symm.trans ((congrArg T he).trans hp)
  have hGermOff {y : M} (hy : y ∉ T.target) : g =ᶠ[𝓝 y] f :=
    (hK.isClosed.isOpen_compl.eventually_mem (show y ∈ Kᶜ from fun h => hy (hKT h))).mono hOff
  have hInvP : T.symm p = 0 := hp ▸ T.left_inv hCentre
  have hpT : p ∈ T.target := hp ▸ T.map_source hCentre
  have hGermP : g =ᶠ[𝓝 p] fun x => f x - θ (f p) := by
    let k (y : M) := f p - weightedMorseRadiusSq κ (T.symm y)
    have hKCont : ContinuousAt k p := continuousAt_const.sub
      ((contDiff_weightedMorseRadiusSq κ).continuous.continuousAt.comp
        (T.continuousOn_symm.continuousAt (T.open_target.mem_nhds hpT)))
    have hkP : k p = f p := by
      dsimp [k]
      rw [hInvP]
      simp [weightedMorseRadiusSq]
    have hk : Tendsto k (𝓝 p) (𝓝 (f p)) := by
      have he : Tendsto k (𝓝 p) (𝓝 (k p)) := hKCont
      rwa [hkP] at he
    filter_upwards [T.open_target.eventually_mem hpT, hk.eventually hθGerm] with y hy hθY
    have he := hLocal (T.symm y) (T.map_target hy)
    rw [T.right_inv hy] at he
    change θ (f p - weightedMorseRadiusSq κ (T.symm y)) = θ (f p) at hθY
    change g y = f y + -θ (f p - weightedMorseRadiusSq κ (T.symm y)) at he
    rw [hθY] at he
    exact he
  refine ⟨g, hg, hValue, hBelow, ⟨K, hKT, hK, hOff, hBandControl, fun y hy => hCenterCrit y (hKT hy), rfl⟩, ?_, ?_, ?_⟩
  · ext y
    change mfderiv (Model D) R g y = 0 ↔ mfderiv (Model D) R f y = 0
    by_cases hy : y ∈ T.target
    · rw [← T.right_inv hy]
      exact (hDetect hg hμ hμD hModelG _ (T.map_target hy)).trans
        (hDetect hf contDiff_const (fun s => by simp) hModelF _ (T.map_target hy)).symm
    · rw [mfderiv_toModel_eq_of_eventuallyEq (I := Model D) (hGermOff hy)]
      rfl
  · intro y hy
    by_cases hyT : y ∈ T.target
    · have hyp : y = p := hCenterCrit y hyT hy
      subst y
      exact ⟨-θ (f p), hGermP⟩
    · exact ⟨0, (hGermOff hyT).mono (fun _ hs => hs.trans (add_zero _).symm)⟩
  · intro z hz hne
    rw [hDerivative hμ hModelG hz]
    exact fderiv_loweredWeightedQuadraticMorse_gradientField_pos hκ.le
      (hμ.differentiable (by simp)) hμD hne

set_option maxHeartbeats 5400000 in
/-- Lower the critical value to any height strictly between
the bottom of the descending disk chart and the original
critical value. A compactly supported perturbation preserves
the set of critical points. -/
theorem exists_lower_morse_critical_value_in_disk_chart
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f) (p : M)
    (T : OpenPartialHomeomorph (E × V) M)
    (hT : ContMDiffOn (Model (E × V)) (Model D) ∞ T T.source)
    (hTi : ContMDiffOn (Model D) (Model (E × V)) ∞ T.symm T.target)
    (hp : T 0 = p)
    (hHeight : ∀ z ∈ T.source, f (T z) = f p + quadraticMorseFunction z)
    {c d ρ : ℝ} (hcd : c < d) (hdp : d < f p) (hρ : 0 < ρ)
    (hDomain : closedBall (0 : E) (Real.sqrt (f p - c)) ×ˢ closedBall (0 : V) ρ ⊆ T.source) :
    ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ g p = d ∧ (∀ y, g y ≤ f y) ∧
      (∃ K ⊆ T.target, IsCompact K ∧ EqOn g f Kᶜ ∧ K ⊆ f ⁻¹' Ici c ∧
        (∀ y ∈ K, mfderiv (Model D) R f y = 0 → y = p)) ∧
      {y | mfderiv (Model D) R g y = 0} = {y | mfderiv (Model D) R f y = 0} ∧
      (∀ y, mfderiv (Model D) R f y = 0 → ∃ a : ℝ, g =ᶠ[𝓝 y] fun x => f x + a) ∧
      ∀ z ∈ T.source, z ≠ 0 →
        0 < fderiv ℝ (g ∘ T) z (quadraticMorseGradientField z) := by
  obtain ⟨g, hg, hgp, hBelow, ⟨K, hKT, hK, hOff, hBound, hCritK, _⟩, hCrit, hGerm, hSlope⟩ :=
    exists_lower_morse_critical_value_in_disk_chart_with_band_control f hf p T hT hTi hp
      hHeight hcd hdp hρ hDomain
  exact ⟨g, hg, hgp, hBelow, ⟨K, hKT, hK, hOff, fun y hy => (hBound y hy).1.trans (hBelow y), hCritK⟩,
    hCrit, hGerm, hSlope⟩

end

end Uniruledness.AbelianCover
