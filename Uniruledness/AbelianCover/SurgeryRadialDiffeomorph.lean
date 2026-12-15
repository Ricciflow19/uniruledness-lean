import Uniruledness.AbelianCover.SurgeryRadiusReparametrization
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Extend the surgery collar's radial change to the entire normal disk. -/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Classical in
/-- Change the norm of a nonzero vector by a scalar function, fixing its
direction and the origin. -/
def radialNormMap (φ : ℝ → ℝ) (x : V) : V :=
  if x = 0 then 0 else (φ ‖x‖ / ‖x‖) • x

private theorem radialNormMap_norm (φ : ℝ → ℝ) (hφ : ∀ s > 0, 0 < φ s) {x : V} (hx : x ≠ 0) :
    ‖radialNormMap φ x‖ = φ ‖x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [radialNormMap, ite_eq_right hx, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hφ _ hr) hr),
    div_mul_cancel₀ _ hr.ne']

private theorem radialNormMap_comp_cancel (φ ψ : ℝ → ℝ) (hφ : ∀ s > 0, 0 < φ s)
    (hCancel : ∀ s > 0, ψ (φ s) = s) (x : V) :
    radialNormMap ψ (radialNormMap φ x) = x := by
  by_cases hx : x = 0
  · subst x
    simp [radialNormMap]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hn := radialNormMap_norm φ hφ hx
    have hl : radialNormMap φ x ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hφ _ hr)
    rw [radialNormMap, ite_eq_right hl, hn, hCancel _ hr,
      radialNormMap, ite_eq_right hx, smul_smul]
    rw [show ‖x‖ / φ ‖x‖ * (φ ‖x‖ / ‖x‖) = 1 from by field_simp [(hφ _ hr).ne', hr.ne'], one_smul]

private theorem radialNormMap_contDiff (φ : ℝ → ℝ) (k : ℝ)
    (hφ : ∀ s > 0, ContDiffAt ℝ ∞ φ s)
    {δ : ℝ} (hδ : 0 < δ) (hLinear : ∀ s ∈ Ioo 0 δ, φ s = k * s) :
    ContDiff ℝ ∞ (radialNormMap (V := V) φ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_id.const_smul k).congr_of_eventuallyEq
    have hCont : ContinuousAt (norm : V → ℝ) (0 : V) := continuous_norm.continuousAt
    have hNear : ∀ᶠ y : V in 𝓝 0, ‖y‖ < δ :=
      hCont.eventually (isOpen_Iio.eventually_mem
        (show ‖(0 : V)‖ ∈ Iio δ from by simp only [norm_zero, mem_Iio]; exact hδ))
    filter_upwards [hNear] with y hy
    by_cases h0 : y = 0
    · simp [h0, radialNormMap]
    · have hp : 0 < ‖y‖ := norm_pos_iff.mpr h0
      rw [radialNormMap, ite_eq_right h0, hLinear _ ⟨hp, hy⟩, mul_div_cancel_right₀ _ hp.ne']
      rfl
  · have hn : ContDiffAt ℝ ∞ (norm : V → ℝ) x := contDiffAt_norm ℝ hx
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hSm := (((hφ _ hp).comp x hn).div hn hp.ne').smul contDiffAt_id
    apply hSm.congr_of_eventuallyEq
    exact (isOpen_compl_singleton.eventually_mem (show x ∈ ({0}ᶜ : Set V) from hx)).mono fun y hy =>
      ite_eq_right hy

/-- The logarithmic surgery radius extends to a smooth radial
diffeomorphism at the disk center, where it is a linear dilation. -/
theorem exists_surgeryRadialDiffeomorph {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    ∃ (κ : ℝ) (r : ℝ → ℝ) (F : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V), 0 < κ ∧
      ContDiff ℝ ∞ r ∧ StrictMono r ∧ range r = Ioi 0 ∧
      (∀ s ≤ ε, r s = κ * Real.exp s) ∧ (∀ s ≥ 2 * ε, r s = s) ∧
      F 0 = 0 ∧
      (∀ x, x ≠ 0 → F x = (r (Real.log ‖x‖ + d) / ‖x‖) • x) ∧
      ∀ (s : ℝ) (v : V), ‖v‖ = 1 → F (Real.exp s • v) = r (s + d) • v := by
  obtain ⟨κ, r, S, hκ, hr, hRStrict, hrPos, hInner, hOuter, hInv, hSR, hInvInner⟩ :=
    exists_surgeryRadiusReparametrization_with_inverse hε
  let φ (t : ℝ) := r (Real.log t + d)
  let ψ (t : ℝ) := Real.exp (S t - d)
  have hφ (t : ℝ) (_ : 0 < t) : 0 < φ t := hrPos _
  have hψ (t : ℝ) (_ : 0 < t) : 0 < ψ t := Real.exp_pos _
  have hφSm (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ ∞ φ t :=
    hr.contDiffAt.comp t ((Real.contDiffAt_log.mpr ht.ne').add contDiffAt_const)
  have hψSm (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ ∞ ψ t :=
    Real.contDiff_exp.contDiffAt.comp t ((hInv t ht).1.sub contDiffAt_const)
  have hφLin (t : ℝ) (ht : t ∈ Ioo 0 (Real.exp (ε - d))) : φ t = (κ * Real.exp d) * t := by
    have h : Real.log t + d ≤ ε := by
      have h := (Real.log_lt_iff_lt_exp ht.1).mpr ht.2
      linarith
    change r (Real.log t + d) = _
    rw [hInner _ h, Real.exp_add, Real.exp_log ht.1]
    ring
  have hψLin (t : ℝ) (ht : t ∈ Ioo 0 (κ * Real.exp ε)) : ψ t = (κ⁻¹ * Real.exp (-d)) * t := by
    change Real.exp (S t - d) = _
    rw [hInvInner t ht.1 ht.2.le, sub_eq_add_neg, Real.exp_add, Real.exp_log (div_pos ht.1 hκ)]
    rw [div_eq_mul_inv]
    ring
  have hψφ (t : ℝ) (ht : 0 < t) : ψ (φ t) = t := by
    change Real.exp (S (r (Real.log t + d)) - d) = _
    rw [hSR, add_sub_cancel_right, Real.exp_log ht]
  have hφψ (t : ℝ) (ht : 0 < t) : φ (ψ t) = t := by
    change r (Real.log (Real.exp (S t - d)) + d) = _
    rw [Real.log_exp, sub_add_cancel, (hInv t ht).2]
  let F : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V :=
    { toFun := radialNormMap φ
      invFun := radialNormMap ψ
      left_inv := radialNormMap_comp_cancel φ ψ hφ hψφ
      right_inv := radialNormMap_comp_cancel ψ φ hψ hφψ
      contMDiff_toFun := (radialNormMap_contDiff φ (κ * Real.exp d) hφSm (Real.exp_pos _) hφLin).contMDiff
      contMDiff_invFun :=
        (radialNormMap_contDiff ψ (κ⁻¹ * Real.exp (-d)) hψSm (mul_pos hκ (Real.exp_pos _)) hψLin).contMDiff }
  have hrng : range r = Ioi 0 := by
    ext t
    exact ⟨fun ⟨s, hs⟩ => hs ▸ hrPos s, fun ht => ⟨S t, (hInv t ht).2⟩⟩
  refine ⟨κ, r, F, hκ, hr, hRStrict, hrng, hInner, hOuter, ?_, ?_, ?_⟩
  · change radialNormMap φ (0 : V) = 0
    simp [radialNormMap]
  · intro x hx
    exact ite_eq_right hx
  · intro s v hv
    have hn : ‖Real.exp s • v‖ = Real.exp s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hv, mul_one]
    have hx : Real.exp s • v ≠ 0 := norm_pos_iff.mp (hn.symm ▸ Real.exp_pos s)
    change radialNormMap φ (Real.exp s • v) = _
    rw [radialNormMap, ite_eq_right hx, hn]
    change (r (Real.log (Real.exp s) + d) / Real.exp s) • (Real.exp s • v) = _
    rw [Real.log_exp, smul_smul, div_mul_cancel₀ _ (Real.exp_pos _).ne']

end

end Uniruledness.AbelianCover
