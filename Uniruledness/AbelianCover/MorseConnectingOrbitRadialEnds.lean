import Uniruledness.AbelianCover.MorseFlowOrbitMeetsLocalSphere

/-! A trajectory approaching a matching Morse center
follows a single exact radial half-axis near that end. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E V M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace M]

variable (c : OpenPartialHomeomorph M (E × V)) (Φ : M × ℝ → M)
  (hZero : ∀ x, Φ (x, 0) = x) (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
  {U : Set M} (hU : IsOpen U) (hUS : U ⊆ c.source)
  (hModel : ∀ z : E × V, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
    (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧
      c.symm (quadraticMorseGradientFlow t z) ∈ U) →
    ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z))
  {x p : M} (hpU : p ∈ U) (h₀ : c p = 0)

include hU hUS hpU h₀ in
private theorem exists_morse_radial_chart_ball :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ ball (0 : E × V) R, z ∈ c.target ∧ c.symm z ∈ U := by
  let O := c '' U
  have hO : IsOpen O := c.isOpen_image_of_subset_source hU hUS
  have hO₀ : (0 : E × V) ∈ O := ⟨p, hpU, h₀⟩
  obtain ⟨R, hR, hBall⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hO₀)
  refine ⟨R, hR, fun z hz => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hBall hz
  exact ⟨c.map_source (hUS hw), (c.left_inv (hUS hw)).symm ▸ hw⟩

include hZero hAdd hU hUS hModel hpU h₀ in
/-- A backward-asymptotic trajectory contains a whole
positive radial segment in the matching chart. -/
theorem exists_morse_connecting_orbit_positive_radial_end
    (hLim : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p)) (hne : x ≠ p) :
    ∃ (ρ : ℝ) (v : V), 0 < ρ ∧ ‖v‖ = 1 ∧
      ∀ r ∈ Ioo 0 ρ, (0, r • v) ∈ c.target ∧ ∃ t, Φ (x, t) = c.symm (0, r • v) := by
  obtain ⟨R, hR, hBall⟩ := exists_morse_radial_chart_ball c hU hUS hpU h₀
  obtain ⟨S, hS, _, hDisk⟩ :=
    exists_morseGradientFlow_stable_unstable_disks c (hUS hpU) h₀ Φ hU hpU hUS hModel
  let ρ := min S R / 2
  have hρ : 0 < ρ := half_pos (lt_min hS hR)
  have hHalf : ρ < min S R := half_lt_self (lt_min hS hR)
  have hρS : ρ < S := hHalf.trans_le (min_le_left _ _)
  have hρR : ρ < R := hHalf.trans_le (min_le_right _ _)
  obtain ⟨t₀, v₀, ht₀⟩ :=
    exists_morseGradientFlow_meets_positive_sphere c Φ hZero hAdd hU hUS hModel
      hpU h₀ hLim hne hρ hρR hBall
  have hv₀ := mem_sphere_zero_iff_norm.mp v₀.property
  let v : V := ρ⁻¹ • v₀.val
  have hv : ‖v‖ = 1 := by
    rw [show ‖v‖ = ‖ρ⁻¹ • v₀.val‖ from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),
      hv₀, inv_mul_cancel₀ hρ.ne']
  refine ⟨ρ, v, hρ, hv, ?_⟩
  intro r hr
  have hAxisNorm : ‖((0 : E), r • v)‖ = r := by
    simp [Prod.norm_def, norm_smul, hv, Real.norm_of_nonneg hr.1.le, hr.1.le]
  refine ⟨(hBall _ (mem_ball_zero_iff.mpr (hAxisNorm.symm ▸ hr.2.trans hρR))).1, ?_⟩
  let s := Real.log (r / ρ)
  have hs : s ≤ 0 := Real.log_nonpos (div_nonneg hr.1.le hρ.le)
    ((div_le_one hρ).mpr hr.2.le)
  have he := (hDisk v₀.val (hv₀.symm ▸ hρS)).1 s hs
  have hScale : Real.exp s • v₀.val = r • v := by
    rw [show Real.exp s = r / ρ from Real.exp_log (div_pos hr.1 hρ)]
    simp only [v, smul_smul, div_eq_mul_inv]
  refine ⟨t₀ + s, ?_⟩
  rw [hAdd, ht₀, he, hScale]

include hZero hAdd hU hUS hModel hpU h₀ in
/-- A forward-asymptotic trajectory contains a whole
negative radial segment in the matching chart. -/
theorem exists_morse_connecting_orbit_negative_radial_end
    (hLim : Tendsto (fun t => Φ (x, t)) atTop (𝓝 p)) (hne : x ≠ p) :
    ∃ (ρ : ℝ) (v : E), 0 < ρ ∧ ‖v‖ = 1 ∧
      ∀ r ∈ Ioo 0 ρ, (r • v, 0) ∈ c.target ∧ ∃ t, Φ (x, t) = c.symm (r • v, 0) := by
  obtain ⟨R, hR, hBall⟩ := exists_morse_radial_chart_ball c hU hUS hpU h₀
  obtain ⟨S, hS, hDisk, _⟩ :=
    exists_morseGradientFlow_stable_unstable_disks c (hUS hpU) h₀ Φ hU hpU hUS hModel
  let ρ := min S R / 2
  have hρ : 0 < ρ := half_pos (lt_min hS hR)
  have hHalf : ρ < min S R := half_lt_self (lt_min hS hR)
  have hρS : ρ < S := hHalf.trans_le (min_le_left _ _)
  have hρR : ρ < R := hHalf.trans_le (min_le_right _ _)
  obtain ⟨t₀, v₀, ht₀⟩ :=
    exists_morseGradientFlow_meets_negative_sphere c Φ hZero hAdd hU hUS hModel
      hpU h₀ hLim hne hρ hρR hBall
  have hv₀ := mem_sphere_zero_iff_norm.mp v₀.property
  let v : E := ρ⁻¹ • v₀.val
  have hv : ‖v‖ = 1 := by
    rw [show ‖v‖ = ‖ρ⁻¹ • v₀.val‖ from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),
      hv₀, inv_mul_cancel₀ hρ.ne']
  refine ⟨ρ, v, hρ, hv, ?_⟩
  intro r hr
  have hAxisNorm : ‖(r • v, (0 : V))‖ = r := by
    simp [Prod.norm_def, norm_smul, hv, Real.norm_of_nonneg hr.1.le, hr.1.le]
  refine ⟨(hBall _ (mem_ball_zero_iff.mpr (hAxisNorm.symm ▸ hr.2.trans hρR))).1, ?_⟩
  let s := Real.log (r / ρ)
  have hs : s ≤ 0 := Real.log_nonpos (div_nonneg hr.1.le hρ.le)
    ((div_le_one hρ).mpr hr.2.le)
  have he := (hDisk v₀.val (hv₀.symm ▸ hρS)).1 (-s) (neg_nonneg.mpr hs)
  have hScale : Real.exp s • v₀.val = r • v := by
    rw [show Real.exp s = r / ρ from Real.exp_log (div_pos hr.1 hρ)]
    simp only [v, smul_smul, div_eq_mul_inv]
  refine ⟨t₀ + -s, ?_⟩
  rw [hAdd, ht₀, he, neg_neg, hScale]

end

end Uniruledness.AbelianCover
