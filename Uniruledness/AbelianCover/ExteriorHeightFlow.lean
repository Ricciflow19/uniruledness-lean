import Uniruledness.AbelianCover.RegularBandExteriorFlow

/-! Unit-height flow between the exteriors of a cut in a critical band. -/

namespace Uniruledness.AbelianCover

open Function Set
open scoped ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem deriv_comp_integralCurve (f : M → ℝ)
    (hf : MDifferentiable (Model E) (Model ℝ) f)
    (W : ∀ x : M, TangentSpace (Model E) x) {γ : ℝ → M}
    (hγ : IsMIntegralCurve (I := Model E) γ W) (t d : ℝ)
    (hW : mfderiv (Model E) (Model ℝ) f (γ t) (W (γ t)) = d) :
    HasDerivAt (f ∘ γ) d t := by
  let D : TangentSpace (Model E) (γ t) →L[ℝ] ℝ := mfderiv (Model E) (Model ℝ) f (γ t)
  have h := HasMFDerivAt.comp t (hf (γ t)).hasMFDerivAt (hγ t)
  have hF : HasFDerivAt (f ∘ γ) (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (W (γ t)))) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp h
  have h1 : (1 : ℝ →L[ℝ] ℝ).smulRight (W (γ t)) 1 = W (γ t) := by
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
  have h' := hF.hasDerivAt
  change HasDerivAt (f ∘ γ) (D ((1 : ℝ →L[ℝ] ℝ).smulRight (W (γ t)) 1)) t at h'
  have hW' : D (W (γ t)) = d := hW
  rwa [h1, hW'] at h'

set_option maxHeartbeats 2200000 in
/-- The height flow identifies the strict exteriors, in both directions,
as long as the flow is tangent to a collar of the radial cut. -/
theorem exteriorLevels_iff_of_heightFlow (f ρ : M → ℝ)
    (hf : ContMDiff (Model E) (Model ℝ) ∞ f) (hρ : ContMDiff (Model E) (Model ℝ) ∞ ρ)
    (W : ∀ x : M, TangentSpace (Model E) x) (Φ : M × ℝ → M)
    (hΦ : ContMDiff ((Model E).prod (Model ℝ)) (Model E) ∞ Φ)
    (hZero : ∀ p, Φ (p, 0) = p)
    (hFlow : ∀ p, IsMIntegralCurve (I := Model E) (fun t => Φ (p, t)) W)
    (hAdd : ∀ p s t, Φ (p, s + t) = Φ (Φ (p, s), t))
    {l u a b R ε : ℝ} (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) (hε : 0 < ε)
    (hW : ∀ p, f p ∈ Ioo l u → R ≤ ρ p →
      mfderiv (Model E) (Model ℝ) f p (W p) = (1 : ℝ))
    (hRad : ∀ p, f p ∈ Ioo l u → ρ p ∈ Ioo (R - ε) (R + ε) →
      mfderiv (Model E) (Model ℝ) ρ p (W p) = (0 : ℝ)) :
    ∀ p, f p = a ∧ R < ρ p ↔ f (Φ (p, b - a)) = b ∧ R < ρ (Φ (p, b - a)) := by
  have hMap (x : M) {c d : ℝ} (hc : c ∈ Ioo l u) (hd : d ∈ Ioo l u)
      (hx : f x = c ∧ R < ρ x) : f (Φ (x, d - c)) = d ∧ R < ρ (Φ (x, d - c)) := by
    let γ (t : ℝ) := Φ (x, t)
    let g := f ∘ γ
    let S := ρ ∘ γ
    have hγ : Continuous γ := hΦ.continuous.comp (continuous_const.prodMk continuous_id)
    have hG₀ : g 0 = c := (congrArg f (hZero x)).trans hx.1
    have hR₀ : R < S 0 := by simpa only [S, comp_apply, γ, hZero] using hx.2
    have hSafe (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) (d - c)) : g 0 + (t - 0) ∈ Ioo l u := by
      rw [hG₀, sub_zero]
      rcases le_total c d with hcd | hdc
      · rw [uIcc_of_le (sub_nonneg.mpr hcd)] at ht
        exact ⟨by linarith [hc.1, ht.1], by linarith [hd.2, ht.2]⟩
      · rw [uIcc_of_ge (sub_nonpos.mpr hdc)] at ht
        exact ⟨by linarith [hd.1, ht.1], by linarith [hc.2, ht.2]⟩
    have hDer (t : ℝ) (ht : g t ∈ Ioo l u) (hRt : R ≤ S t) : HasDerivAt g 1 t :=
      deriv_comp_integralCurve f (hf.mdifferentiable (by simp)) W (hFlow x) t 1 (hW _ ht hRt)
    have hRDer (t : ℝ) (ht : g t ∈ Ioo l u) (hRt : S t ∈ Ioo (R - ε) (R + ε)) : HasDerivAt S 0 t :=
      deriv_comp_integralCurve ρ (hρ.mdifferentiable (by simp)) W (hFlow x) t 0 (hRad _ ht hRt)
    obtain ⟨hG, hR⟩ := eqOn_affine_and_stays_outside_of_tangent_cut g S
      (hf.continuous.comp hγ) (hρ.continuous.comp hγ) (left_mem_uIcc (a := (0 : ℝ)) (b := d - c))
      hε hR₀ hSafe hDer hRDer _ right_mem_uIcc
    rw [hG₀, show c + (d - c - 0) = d by ring] at hG
    exact ⟨hG, hR⟩
  intro p
  refine ⟨hMap p ha hb, fun h => ?_⟩
  have hBack := hMap _ hb ha h
  rwa [← hAdd, show b - a + (a - b) = 0 by ring, hZero] at hBack

end

end Uniruledness.AbelianCover
