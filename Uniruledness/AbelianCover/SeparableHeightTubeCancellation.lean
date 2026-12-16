import Uniruledness.AbelianCover.SeparableHeightCancellationModel
import Uniruledness.AbelianCover.CompactChartHeightPerturbation

/-! A controlled separable height change removes the
critical points in its compact chart region and preserves
the critical set outside that region. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E V D : Type*} {M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ
private abbrev S := Model (ℝ × (E × V))

/-- The closed transverse radial disk is compact. -/
theorem isCompact_morse_transverse_disk (r : ℝ) :
    IsCompact {w : E × V | morseTransverseRadiusSq w ≤ r} := by
  refine (isCompact_closedBall (0 : E × V) (Real.sqrt r)).of_isClosed_subset
    (isClosed_le contDiff_morseTransverseRadiusSq.continuous continuous_const) ?_
  intro w hw
  change ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ≤ r at hw
  apply mem_closedBall_zero_iff.mpr
  apply norm_prod_le_iff.mpr
  constructor <;> apply Real.le_sqrt_of_sq_le <;> nlinarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖]

set_option maxHeartbeats 6500000 in
/-- A compactly supported longitudinal replacement cancels
the critical set in a separable tube when the occupied
transverse coefficients remain nonzero. -/
theorem exists_remove_critical_points_in_separable_height_tube_with_local_formula
    {f : M → ℝ} (hf : ContMDiff (Model D) R ∞ f)
    (T : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hT : ContMDiffOn (S (E := E) (V := V)) (Model D) ∞ T T.source)
    (hTi : ContMDiffOn (Model D) (S (E := E) (V := V)) ∞ T.symm T.target)
    {l u r : ℝ}
    (hDomain : Icc l u ×ˢ {w : E × V | morseTransverseRadiusSq w ≤ r} ⊆ T.source)
    (h β χ : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hβ : ContDiff ℝ ∞ β) (hχ : ContDiff ℝ ∞ χ)
    (hProfile : ∀ z ∈ T.source, f (T z) = h z.1 + quadraticMorseFunction z.2)
    (hβSupp : ∀ t ∉ Icc l u, β t = 0) (hχSupp : ∀ s > r, χ s = 0) (hχ₀ : χ 0 = 1)
    (hNegative : ∀ t ∈ Icc l u, ∀ w : E × V, morseTransverseRadiusSq w ≤ r →
      w.1 ≠ 0 → β t * deriv χ (morseTransverseRadiusSq w) ≠ 1)
    (hPositive : ∀ t ∈ Icc l u, ∀ w : E × V, morseTransverseRadiusSq w ≤ r →
      w.2 ≠ 0 → β t * deriv χ (morseTransverseRadiusSq w) ≠ -1)
    (hLongitudinal : ∀ t ∈ Icc l u, deriv h t + deriv β t ≠ 0) :
    let K := T '' (Icc l u ×ˢ {w : E × V | morseTransverseRadiusSq w ≤ r})
    ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ EqOn g f Kᶜ ∧
      (∀ z ∈ T.source, g (T z) = f (T z) + β z.1 * χ (morseTransverseRadiusSq z.2)) ∧
      {x | mfderiv (Model D) R g x = 0} = {x | mfderiv (Model D) R f x = 0} \ K := by
  classical
  dsimp only
  let A := Icc l u ×ˢ {w : E × V | morseTransverseRadiusSq w ≤ r}
  let K := T '' A
  let Δ (z : ℝ × (E × V)) := β z.1 * χ (morseTransverseRadiusSq z.2)
  have hΔ : ContDiff ℝ ∞ Δ :=
    (hβ.comp contDiff_fst).mul (hχ.comp (contDiff_morseTransverseRadiusSq.comp contDiff_snd))
  have hZero (z : ℝ × (E × V)) (hz : z ∉ A) : Δ z = 0 := by
    by_cases hTime : z.1 ∈ Icc l u
    · have hRadius := lt_of_not_ge (fun h : morseTransverseRadiusSq z.2 ≤ r => hz ⟨hTime, h⟩)
      simp only [Δ, hχSupp _ hRadius, mul_zero]
    · simp only [Δ, hβSupp _ hTime, zero_mul]
  obtain ⟨g, hg, hK, hFixed, hInChart⟩ :=
    exists_compact_chart_height_perturbation hf T hTi (isCompact_Icc.prod (isCompact_morse_transverse_disk r))
      hDomain Δ hΔ hZero
  have hRegular (x : M) (hx : x ∈ K) : mfderiv (Model D) R g x ≠ 0 := by
    obtain ⟨z, hz, rfl⟩ := hx
    have hzT := hDomain hz
    have hxT := T.map_source hzT
    have hGerm : g ∘ T =ᶠ[𝓝 z] modifiedSeparableMorseHeight h β χ := by
      filter_upwards [T.open_source.eventually_mem hzT] with w hw
      change g (T w) = modifiedSeparableMorseHeight h β χ w
      rw [hInChart w hw, hProfile w hw]
      rfl
    intro hd
    have hChart := (fderiv_smooth_openChart_eq_zero_iff_mfderiv_eq_zero hg T.symm hTi hT hxT).mpr hd
    change fderiv ℝ (g ∘ T) (T.symm (T z)) = 0 at hChart
    rw [T.left_inv hzT, hGerm.fderiv_eq] at hChart
    exact fderiv_modifiedSeparableMorseHeight_ne_zero_of_coefficients (hh.differentiable (by simp))
      (hβ.differentiable (by simp)) (hχ.differentiable (by simp)) hχ₀ z
      (hNegative z.1 hz.1 z.2 hz.2) (hPositive z.1 hz.1 z.2 hz.2)
      (hLongitudinal z.1 hz.1) hChart
  refine ⟨g, hg, hFixed, hInChart, ?_⟩
  ext x
  change mfderiv (Model D) R g x = 0 ↔ mfderiv (Model D) R f x = 0 ∧ x ∉ K
  by_cases hx : x ∈ K
  · exact ⟨fun h => (hRegular x hx h).elim, fun h => (h.2 hx).elim⟩
  · have he : g =ᶠ[𝓝 x] f := (hK.isClosed.isOpen_compl.eventually_mem hx).mono hFixed
    rw [he.mfderiv_eq]
    exact ⟨fun h => ⟨h, hx⟩, And.left⟩

set_option maxHeartbeats 6500000 in
/-- A compactly supported longitudinal replacement cancels
the critical set in a separable tube when the occupied
transverse coefficients remain nonzero. -/
theorem exists_remove_critical_points_in_separable_height_tube_of_coefficients
    {f : M → ℝ} (hf : ContMDiff (Model D) R ∞ f)
    (T : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hT : ContMDiffOn (S (E := E) (V := V)) (Model D) ∞ T T.source)
    (hTi : ContMDiffOn (Model D) (S (E := E) (V := V)) ∞ T.symm T.target)
    {l u r : ℝ}
    (hDomain : Icc l u ×ˢ {w : E × V | morseTransverseRadiusSq w ≤ r} ⊆ T.source)
    (h β χ : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hβ : ContDiff ℝ ∞ β) (hχ : ContDiff ℝ ∞ χ)
    (hProfile : ∀ z ∈ T.source, f (T z) = h z.1 + quadraticMorseFunction z.2)
    (hβSupp : ∀ t ∉ Icc l u, β t = 0) (hχSupp : ∀ s > r, χ s = 0) (hχ₀ : χ 0 = 1)
    (hNegative : ∀ t ∈ Icc l u, ∀ w : E × V, morseTransverseRadiusSq w ≤ r →
      w.1 ≠ 0 → β t * deriv χ (morseTransverseRadiusSq w) ≠ 1)
    (hPositive : ∀ t ∈ Icc l u, ∀ w : E × V, morseTransverseRadiusSq w ≤ r →
      w.2 ≠ 0 → β t * deriv χ (morseTransverseRadiusSq w) ≠ -1)
    (hLongitudinal : ∀ t ∈ Icc l u, deriv h t + deriv β t ≠ 0) :
    let K := T '' (Icc l u ×ˢ {w : E × V | morseTransverseRadiusSq w ≤ r})
    ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ EqOn g f Kᶜ ∧
      {x | mfderiv (Model D) R g x = 0} = {x | mfderiv (Model D) R f x = 0} \ K := by
  obtain ⟨g, hg, hEq, _, hCrit⟩ :=
    exists_remove_critical_points_in_separable_height_tube_with_local_formula hf T hT hTi hDomain
      h β χ hh hβ hχ hProfile hβSupp hχSupp hχ₀ hNegative hPositive hLongitudinal
  exact ⟨g, hg, hEq, hCrit⟩

/-- The quantitative cutoff bound implies regularity in
both transverse blocks. -/
theorem exists_remove_critical_points_in_separable_height_tube
    {f : M → ℝ} (hf : ContMDiff (Model D) R ∞ f)
    (T : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hT : ContMDiffOn (S (E := E) (V := V)) (Model D) ∞ T T.source)
    (hTi : ContMDiffOn (Model D) (S (E := E) (V := V)) ∞ T.symm T.target)
    {l u r : ℝ}
    (hDomain : Icc l u ×ˢ {w : E × V | morseTransverseRadiusSq w ≤ r} ⊆ T.source)
    (h β χ : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hβ : ContDiff ℝ ∞ β) (hχ : ContDiff ℝ ∞ χ)
    (hProfile : ∀ z ∈ T.source, f (T z) = h z.1 + quadraticMorseFunction z.2)
    (hβSupp : ∀ t ∉ Icc l u, β t = 0) (hχSupp : ∀ s > r, χ s = 0) (hχ₀ : χ 0 = 1)
    (hTransverse : ∀ t ∈ Icc l u, ∀ s ∈ Icc 0 r, |β t * deriv χ s| < 1)
    (hLongitudinal : ∀ t ∈ Icc l u, deriv h t + deriv β t ≠ 0) :
    let K := T '' (Icc l u ×ˢ {w : E × V | morseTransverseRadiusSq w ≤ r})
    ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ EqOn g f Kᶜ ∧
      {x | mfderiv (Model D) R g x = 0} = {x | mfderiv (Model D) R f x = 0} \ K := by
  have hBounds (t : ℝ) (ht : t ∈ Icc l u) (w : E × V) (hw : morseTransverseRadiusSq w ≤ r) :=
    abs_lt.mp (hTransverse t ht _ ⟨by unfold morseTransverseRadiusSq; positivity, hw⟩)
  exact exists_remove_critical_points_in_separable_height_tube_of_coefficients hf T hT hTi hDomain
    h β χ hh hβ hχ hProfile hβSupp hχSupp hχ₀ (fun t ht w hw _ => (hBounds t ht w hw).2.ne)
    (fun t ht w hw _ => (hBounds t ht w hw).1.ne') hLongitudinal

end

end Uniruledness.AbelianCover
