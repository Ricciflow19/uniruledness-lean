import Uniruledness.AbelianCover.LocalSmoothRadialDivision

/-! Canonical radial quotients on compact parts of a zero section. -/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Divide by the radial coordinate and use the radial derivative on
the zero section. This definition gives the same quotient in overlapping
neighborhoods in which smooth radial division is possible. -/
def radialDivision (f : ℝ × E → F) (p : ℝ × E) : F :=
  if p.1 = 0 then fderiv ℝ f p (1, 0) else p.1⁻¹ • f p

omit [FiniteDimensional ℝ E] in
@[simp] theorem radialDivision_zero (f : ℝ × E → F) (x : E) :
    radialDivision f (0, x) = fderiv ℝ f (0, x) (1, 0) := ite_eq_left rfl

omit [FiniteDimensional ℝ E] in
/-- The canonical quotient recovers any smooth radial factor on the
whole germ, including points of the zero section. -/
theorem radialDivision_eventuallyEq_of_smooth_factor (f Q : ℝ × E → F) (x₀ : E)
    (hQ : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), ContDiffAt ℝ ∞ Q p)
    (h : f =ᶠ[𝓝 ((0 : ℝ), x₀)] fun p => p.1 • Q p) :
    radialDivision f =ᶠ[𝓝 ((0 : ℝ), x₀)] Q := by
  filter_upwards [h, h.eventuallyEq_nhds, hQ] with p hp he hSmooth
  by_cases hr : p.1 = 0
  · obtain ⟨r, x⟩ := p
    change r = 0 at hr
    subst r
    rw [radialDivision_zero, he.fderiv_eq]
    have hD := ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.smul
      ((hSmooth.differentiableAt (by simp)).hasFDerivAt)).fderiv
    change fderiv ℝ (fun p : ℝ × E => p.1 • Q p) (0, x) = _ at hD
    rw [hD]
    simp
  · rw [radialDivision, ite_eq_right hr, hp, smul_smul, inv_mul_cancel₀ hr, one_smul]

omit [FiniteDimensional ℝ E] in
/-- Dividing twice recovers the coefficient of a quadratic radial
factor, including its smooth value at zero. -/
theorem radialDivision_twice_eventuallyEq_of_smooth_factor (f Q : ℝ × E → F) (x₀ : E)
    (hQ : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), ContDiffAt ℝ ∞ Q p)
    (h : f =ᶠ[𝓝 ((0 : ℝ), x₀)] fun p => p.1 ^ 2 • Q p) :
    radialDivision (radialDivision f) =ᶠ[𝓝 ((0 : ℝ), x₀)] Q := by
  have h₁ : f =ᶠ[𝓝 ((0 : ℝ), x₀)] fun p => p.1 • (p.1 • Q p) :=
    h.mono fun p hp => by simpa only [smul_smul, pow_two] using hp
  exact radialDivision_eventuallyEq_of_smooth_factor (radialDivision f) Q x₀ hQ
    (radialDivision_eventuallyEq_of_smooth_factor f (fun p => p.1 • Q p) x₀
      (hQ.mono fun _ h => contDiffAt_fst.smul h) h₁)

private theorem radialDivision_eventually_smooth_of_factor
    (f : ℝ × E → F) (x₀ : E) (Q : ℝ × E → F) (hQ : ContDiff ℝ ∞ Q)
    (hFactor : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), f p = p.1 • Q p)
    (hValue : ∀ᶠ x in 𝓝 x₀, Q (0, x) = fderiv ℝ f (0, x) (1, 0)) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), x₀),
      ContDiffAt ℝ ∞ (radialDivision f) p ∧ f p = p.1 • radialDivision f p := by
  have hS : Tendsto (Prod.snd : ℝ × E → E) (𝓝 (0, x₀)) (𝓝 x₀) := continuous_snd.continuousAt
  have hEq : radialDivision f =ᶠ[𝓝 ((0 : ℝ), x₀)] Q := by
    filter_upwards [hFactor, hS.eventually hValue] with p hp hz
    by_cases hr : p.1 = 0
    · obtain ⟨u, x⟩ := p
      change u = 0 at hr
      subst u
      exact (radialDivision_zero f x).trans hz.symm
    · rw [radialDivision, ite_eq_right hr, hp, smul_smul, inv_mul_cancel₀ hr, one_smul]
  filter_upwards [hFactor, hEq.eventuallyEq_nhds] with p hp he
  exact ⟨hQ.contDiffAt.congr_of_eventuallyEq he, he.self_of_nhds.symm ▸ hp⟩

/-- The canonical scalar quotient is smooth on a neighborhood of an
anchor on the zero section, and multiplies back to the original field. -/
theorem radialDivision_eventually_smooth_scalar (f : ℝ × E → ℝ) (x₀ : E)
    (hf : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), ContDiffAt ℝ ∞ f p)
    (h₀ : ∀ᶠ x in 𝓝 x₀, f (0, x) = 0) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), x₀),
      ContDiffAt ℝ ∞ (radialDivision f) p ∧ f p = p.1 • radialDivision f p := by
  obtain ⟨Q, hQ, hFactor, hValue⟩ := exists_local_smooth_radial_factor f x₀ hf h₀
  exact radialDivision_eventually_smooth_of_factor f x₀ Q hQ hFactor hValue

/-- The canonical quotient of a finite coordinate vector field is
smooth near each anchor on the zero section. -/
theorem radialDivision_eventually_smooth_pi {I : Type*} [Fintype I] (f : ℝ × E → I → ℝ) (x₀ : E)
    (hf : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), ContDiffAt ℝ ∞ f p)
    (h₀ : ∀ᶠ x in 𝓝 x₀, f (0, x) = 0) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), x₀),
      ContDiffAt ℝ ∞ (radialDivision f) p ∧ f p = p.1 • radialDivision f p := by
  obtain ⟨Q, hQ, hFactor, hValue⟩ := exists_local_smooth_radial_factor_pi f x₀ hf h₀
  exact radialDivision_eventually_smooth_of_factor f x₀ Q hQ hFactor hValue

/-- A single radial interval suffices for smooth scalar division over a
compact part of the zero section. -/
theorem radialDivision_eventually_smooth_scalar_on_compact (f : ℝ × E → ℝ) {K : Set E} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ∀ᶠ p in 𝓝 ((0 : ℝ), x), ContDiffAt ℝ ∞ f p)
    (h₀ : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, f (0, y) = 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ K,
      ContDiffAt ℝ ∞ (radialDivision f) (r, x) ∧ f (r, x) = r • radialDivision f (r, x) :=
  hK.eventually_forall_of_forall_eventually fun x hx =>
    radialDivision_eventually_smooth_scalar f x (hf x hx) (h₀ x hx)

/-- A single radial interval suffices for canonical division of a
coordinate vector field over a compact part of the zero section. -/
theorem radialDivision_eventually_smooth_pi_on_compact {I : Type*} [Fintype I] (f : ℝ × E → I → ℝ)
    {K : Set E} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ∀ᶠ p in 𝓝 ((0 : ℝ), x), ContDiffAt ℝ ∞ f p)
    (h₀ : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, f (0, y) = 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ K,
      ContDiffAt ℝ ∞ (radialDivision f) (r, x) ∧ f (r, x) = r • radialDivision f (r, x) :=
  hK.eventually_forall_of_forall_eventually fun x hx =>
    radialDivision_eventually_smooth_pi f x (hf x hx) (h₀ x hx)

end

end Uniruledness.AbelianCover
