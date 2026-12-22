import Uniruledness.AbelianCover.AnisotropicSeparableMorseHeight
import Uniruledness.AbelianCover.CompactChartHeightPerturbation
import Uniruledness.AbelianCover.SharpMorseTransverseCutoff
import Mathlib.Analysis.Calculus.MeanValue

/-! A compactly supported cancellation with transverse widths that
follow the longitudinal height. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E V D M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev J (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev R := J ℝ

private theorem isCompact_variable_morse_disk {l u : ℝ} (hlu : l ≤ u)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (ha₀ : ∀ t ∈ Icc l u, 0 < a t)
    (hb₀ : ∀ t ∈ Icc l u, 0 < b t) :
    IsCompact {z : ℝ × (E × V) | z.1 ∈ Icc l u ∧ scaledMorseTransverseRadiusSq (a z.1) (b z.1) z.2 ≤ 1} := by
  obtain ⟨s, hs, hMinA⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlu) ha.continuousOn
  obtain ⟨t, ht, hMinB⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlu) hb.continuousOn
  have has := ha₀ s hs
  have hbt := hb₀ t ht
  have hRad : Continuous (fun z : ℝ × (E × V) => scaledMorseTransverseRadiusSq (a z.1) (b z.1) z.2) :=
    ((ha.comp continuous_fst).mul ((continuous_fst.comp continuous_snd).norm.pow 2)).add
      ((hb.comp continuous_fst).mul ((continuous_snd.comp continuous_snd).norm.pow 2))
  refine ((isCompact_Icc (a := l) (b := u)).prod ((isCompact_closedBall (0 : E) (Real.sqrt (a s)⁻¹)).prod
    (isCompact_closedBall (0 : V) (Real.sqrt (b t)⁻¹)))).of_isClosed_subset
    ((isClosed_Icc.preimage continuous_fst).inter (isClosed_le hRad continuous_const)) ?_
  rintro ⟨w, x, y⟩ ⟨hw, hBound⟩
  change a w * ‖x‖ ^ 2 + b w * ‖y‖ ^ 2 ≤ 1 at hBound
  have hx : a s * ‖x‖ ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hMinA hw) (sq_nonneg _)).trans
      ((le_add_of_nonneg_right (mul_nonneg (hb₀ w hw).le (sq_nonneg _))).trans hBound)
  have hy : b t * ‖y‖ ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hMinB hw) (sq_nonneg _)).trans
      ((le_add_of_nonneg_left (mul_nonneg (ha₀ w hw).le (sq_nonneg _))).trans hBound)
  exact ⟨hw, mem_closedBall_zero_iff.mpr (Real.le_sqrt (norm_nonneg _) (inv_nonneg.mpr has.le) |>.mpr
      (by rwa [inv_eq_one_div, le_div_iff₀ has, mul_comm])),
    mem_closedBall_zero_iff.mpr (Real.le_sqrt (norm_nonneg _) (inv_nonneg.mpr hbt.le) |>.mpr
      (by rwa [inv_eq_one_div, le_div_iff₀ hbt, mul_comm]))⟩

set_option maxHeartbeats 7500000 in
/-- A signed axial change uses the negative width where the change is
downward and the positive width where it is upward. The allowance can
be any fixed fraction strictly smaller than the available squared width. -/
theorem exists_cancel_variable_width_separable_morse_tube
    (f : M → ℝ) (hf : ContMDiff (J D) R ∞ f)
    (T : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hT : ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ T T.source)
    (hTi : ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ T.symm T.target)
    {l u C : ℝ} (hlu : l ≤ u) (hC : 1 < C)
    (a b h β : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hh : ContDiff ℝ ∞ h) (hβ : ContDiff ℝ ∞ β)
    (ha₀ : ∀ t ∈ Icc l u, 0 < a t) (hb₀ : ∀ t ∈ Icc l u, 0 < b t)
    (hProfile : ∀ z ∈ T.source, f (T z) = h z.1 + quadraticMorseFunction z.2)
    (hβSupp : ∀ t ∉ Icc l u, β t = 0)
    (hSmall : ∀ t ∈ Icc l u, -β t * C * a t < 1 ∧ β t * C * b t < 1 ∧
      deriv h t + deriv β t ≠ 0) :
    let A := {z : ℝ × (E × V) | z.1 ∈ Icc l u ∧ scaledMorseTransverseRadiusSq (a z.1) (b z.1) z.2 ≤ 1}
    let K := T '' A
    A ⊆ T.source →
    ∃ g : M → ℝ, ContMDiff (J D) R ∞ g ∧ IsCompact K ∧ EqOn g f Kᶜ ∧
      (∀ z ∈ A, let lo := h z.1 - (a z.1)⁻¹; let hi := h z.1 + (b z.1)⁻¹;
        f (T z) ∈ Icc lo hi ∧ g (T z) ∈ Icc lo hi) ∧
      {x | mfderiv (J D) R g x = 0} = {x | mfderiv (J D) R f x = 0} \ K := by
  dsimp only
  intro hDomain
  let A := {z : ℝ × (E × V) | z.1 ∈ Icc l u ∧ scaledMorseTransverseRadiusSq (a z.1) (b z.1) z.2 ≤ 1}
  let K := T '' A
  have hKDomain : A ⊆ T.source := hDomain
  obtain ⟨χ, hχ, hχ₀, hχSupp, hχRange, hDer⟩ := exists_sharp_morse_transverse_cutoff hC
  let rad (z : ℝ × (E × V)) := scaledMorseTransverseRadiusSq (a z.1) (b z.1) z.2
  let Δ (z : ℝ × (E × V)) := β z.1 * χ (rad z)
  have hΔ : ContDiff ℝ ∞ Δ :=
    (hβ.comp contDiff_fst).mul (hχ.comp (contDiff_variableMorseTransverseRadiusSq ha hb))
  have hZ (z : ℝ × (E × V)) (hz : z ∉ A) : Δ z = 0 := by
    by_cases ht : z.1 ∈ Icc l u
    · have hr : 1 < rad z := lt_of_not_ge (fun hr => hz ⟨ht, hr⟩)
      simp only [Δ, hχSupp _ hr.le, mul_zero]
    · simp only [Δ, hβSupp _ ht, zero_mul]
  have hA : IsCompact A := isCompact_variable_morse_disk hlu ha.continuous hb.continuous ha₀ hb₀
  obtain ⟨g, hg, hK, hFixed, hChart⟩ :=
    exists_compact_chart_height_perturbation hf T hTi hA hKDomain Δ hΔ hZ
  have hInChart (z : ℝ × (E × V)) (hz : z ∈ T.source) :
      g (T z) = variableCutoffMorseHeight a b h β χ z := by
    rw [hChart z hz, hProfile z hz]
    rfl
  have hRegular (x : M) (hx : x ∈ K) : mfderiv (J D) R g x ≠ 0 := by
    obtain ⟨z, hz, rfl⟩ := hx
    have hzT := hKDomain hz
    have hNear : g ∘ T =ᶠ[𝓝 z] variableCutoffMorseHeight a b h β χ :=
      (T.open_source.eventually_mem hzT).mono hInChart
    have ht : z.1 ∈ Icc l u := hz.1
    obtain ⟨hSmallA, hSmallB, hAxis⟩ := hSmall z.1 ht
    obtain ⟨hDerL, hDerU⟩ := hDer (rad z)
    have hNeg : β z.1 * deriv χ (rad z) * a z.1 < 1 := by
      by_cases hβz : 0 ≤ β z.1
      · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hβz hDerU)
          (ha₀ _ ht).le).trans_lt zero_lt_one
      · calc
          β z.1 * deriv χ (rad z) * a z.1 ≤ (β z.1 * (-C)) * a z.1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hDerL (le_of_not_ge hβz)) (ha₀ _ ht).le
          _ < 1 := by rw [mul_neg, ← neg_mul]; exact hSmallA
    have hPos : -1 < β z.1 * deriv χ (rad z) * b z.1 := by
      by_cases hβz : β z.1 ≤ 0
      · exact (by norm_num : (-1 : ℝ) < 0).trans_le
          (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hβz hDerU) (hb₀ _ ht).le)
      · calc
          -1 < -(β z.1 * C * b z.1) := by linarith
          _ = (β z.1 * (-C)) * b z.1 := by ring
          _ ≤ β z.1 * deriv χ (rad z) * b z.1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDerL (le_of_not_ge hβz)) (hb₀ _ ht).le
    intro he
    have hd := (fderiv_smooth_openChart_eq_zero_iff_mfderiv_eq_zero hg T.symm hTi hT (T.map_source hzT)).mpr he
    change fderiv ℝ (g ∘ T) (T.symm (T z)) = 0 at hd
    rw [T.left_inv hzT, hNear.fderiv_eq] at hd
    exact fderiv_variableCutoffMorseHeight_ne_zero (ha.differentiable (by simp)) (hb.differentiable (by simp))
      (hh.differentiable (by simp)) (hβ.differentiable (by simp)) (hχ.differentiable (by simp))
      hχ₀ z hNeg hPos hAxis hd
  refine ⟨g, hg, hK, hFixed, ?_, ?_⟩
  · intro z hz
    have ht : z.1 ∈ Icc l u := hz.1
    have hr : rad z ≤ 1 := hz.2
    have hza := ha₀ z.1 ht
    have hzb := hb₀ z.1 ht
    have hRadEq : rad z = a z.1 * ‖z.2.1‖ ^ 2 + b z.1 * ‖z.2.2‖ ^ 2 := rfl
    have hNegWidth : ‖z.2.1‖ ^ 2 ≤ (a z.1)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hza, mul_comm]
      linarith [mul_nonneg hzb.le (sq_nonneg ‖z.2.2‖)]
    have hPosWidth : ‖z.2.2‖ ^ 2 ≤ (b z.1)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hzb, mul_comm]
      linarith [mul_nonneg hza.le (sq_nonneg ‖z.2.1‖)]
    have hOrig : f (T z) = h z.1 + (‖z.2.2‖ ^ 2 - ‖z.2.1‖ ^ 2) :=
      hProfile z (hKDomain hz)
    have hOrigBand : f (T z) ∈ Icc (h z.1 - (a z.1)⁻¹) (h z.1 + (b z.1)⁻¹) :=
      ⟨by linarith [sq_nonneg ‖z.2.2‖], by linarith [sq_nonneg ‖z.2.1‖]⟩
    have hBound (s : ℝ) : ‖deriv χ s‖ ≤ C := by
      rw [Real.norm_eq_abs, abs_of_nonpos (hDer s).2]
      linarith [(hDer s).1]
    have hSlope := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => hχ.differentiable (by simp) s) (fun s _ => hBound s)
      (mem_univ (1 : ℝ)) (mem_univ (rad z))
    rw [hχSupp 1 le_rfl, sub_zero, Real.norm_eq_abs, abs_of_nonneg (hχRange _).1,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr), neg_sub] at hSlope
    have hNegDelta : -(1 - rad z) * (a z.1)⁻¹ ≤ Δ z := by
      by_cases hβz : 0 ≤ β z.1
      · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hr))
          (inv_nonneg.mpr hza.le)).trans (mul_nonneg hβz (hχRange _).1)
      · have hSmallA := (hSmall _ ht).1
        have h := (lt_div_iff₀ hza).mpr hSmallA
        calc
          -(1 - rad z) * (a z.1)⁻¹ ≤ (1 - rad z) * (β z.1 * C) := by
            rw [neg_mul, ← mul_neg]
            refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hr)
            rw [inv_eq_one_div]
            linarith
          _ = β z.1 * (C * (1 - rad z)) := by ring
          _ ≤ Δ z := mul_le_mul_of_nonpos_left hSlope (le_of_not_ge hβz)
    have hPosDelta : Δ z ≤ (1 - rad z) * (b z.1)⁻¹ := by
      by_cases hβz : β z.1 ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg hβz (hχRange _).1).trans
          (mul_nonneg (sub_nonneg.mpr hr) (inv_nonneg.mpr hzb.le))
      · have hSmallB := (hSmall _ ht).2.1
        calc
          Δ z ≤ β z.1 * (C * (1 - rad z)) := mul_le_mul_of_nonneg_left hSlope (le_of_not_ge hβz)
          _ = (1 - rad z) * (β z.1 * C) := by ring
          _ ≤ (1 - rad z) * (b z.1)⁻¹ := by
            rw [inv_eq_one_div]
            exact mul_le_mul_of_nonneg_left ((lt_div_iff₀ hzb).mpr hSmallB).le (sub_nonneg.mpr hr)
    have hLower : -(1 - rad z) * (a z.1)⁻¹ = -(a z.1)⁻¹ + ‖z.2.1‖ ^ 2 +
        (b z.1 * (a z.1)⁻¹) * ‖z.2.2‖ ^ 2 := by
      rw [hRadEq]
      field_simp [hza.ne']
      ring
    have hUpper : (1 - rad z) * (b z.1)⁻¹ = (b z.1)⁻¹ - ‖z.2.2‖ ^ 2 -
        (a z.1 * (b z.1)⁻¹) * ‖z.2.1‖ ^ 2 := by
      rw [hRadEq]
      field_simp [hzb.ne']
      ring
    rw [hLower] at hNegDelta
    rw [hUpper] at hPosDelta
    refine ⟨hOrigBand, ?_⟩
    rw [mem_Icc, hChart z (hKDomain hz), hOrig]
    refine ⟨?_, ?_⟩
    · linarith [mul_nonneg (mul_nonneg hzb.le (inv_nonneg.mpr hza.le)) (sq_nonneg ‖z.2.2‖),
        sq_nonneg ‖z.2.2‖]
    · linarith [mul_nonneg (mul_nonneg hza.le (inv_nonneg.mpr hzb.le)) (sq_nonneg ‖z.2.1‖),
        sq_nonneg ‖z.2.1‖]
  · ext x
    change mfderiv (J D) R g x = 0 ↔ mfderiv (J D) R f x = 0 ∧ x ∉ K
    by_cases hx : x ∈ K
    · exact ⟨fun he => (hRegular x hx he).elim, fun he => (he.2 hx).elim⟩
    · have he : g =ᶠ[𝓝 x] f := (hK.isClosed.isOpen_compl.eventually_mem hx).mono hFixed
      rw [he.mfderiv_eq]
      exact ⟨fun h => ⟨h, hx⟩, And.left⟩

end

end Uniruledness.AbelianCover
