import Uniruledness.AbelianCover.MorseConnectingOrbitRadialEnds

/-! Opposite radial directions at either end of a
connecting orbit give different points on the same
nearby regular level. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E V M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace M]

private theorem exists_small_radial_branch_radius {ρ S R gap : ℝ}
    (hρ : 0 < ρ) (hS : 0 < S) (hR : 0 < R) (hGap : 0 < gap) :
    ∃ r : ℝ, 0 < r ∧ r < ρ ∧ r < S ∧ r < R ∧ r ^ 2 < gap := by
  let b := min ρ (min S (min R (Real.sqrt gap)))
  have hb : 0 < b := lt_min hρ (lt_min hS (lt_min hR (Real.sqrt_pos.2 hGap)))
  let r := b / 2
  have hr : 0 < r := half_pos hb
  have hlt : r < b := half_lt_self hb
  have hMin : r < min S (min R (Real.sqrt gap)) := hlt.trans_le (min_le_right _ _)
  have hRight : r < min R (Real.sqrt gap) := hMin.trans_le (min_le_right _ _)
  exact ⟨r, hr, hlt.trans_le (min_le_left _ _), hMin.trans_le (min_le_left _ _),
    hRight.trans_le (min_le_left _ _), (Real.lt_sqrt hr.le).mp (hRight.trans_le (min_le_right _ _))⟩

private theorem radial_vector_ne_negative {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : F} (hv : v ≠ 0) : v ≠ -v := by
  intro he
  have hh : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr he
  exact hv ((smul_eq_zero.mp hh).resolve_left two_ne_zero)

variable (f : M → ℝ) (c : OpenPartialHomeomorph M (E × V)) (Φ : M × ℝ → M)
  (hZero : ∀ x, Φ (x, 0) = x) (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
  {U : Set M} (hU : IsOpen U) (hUS : U ⊆ c.source)
  (hModel : ∀ z : E × V, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
    (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧
      c.symm (quadraticMorseGradientFlow t z) ∈ U) →
    ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z))
  {x p : M} (hpU : p ∈ U) (h₀ : c p = 0)
  (hHeight : ∀ z ∈ c.source, f z = f p + quadraticMorseFunction (c z))

include hZero hAdd hU hUS hModel hpU h₀ hHeight in
/-- The opposite outgoing radial branch converges to the
same lower critical point in backward time. Its anchor on
a nearby regular level differs from the connecting point. -/
theorem exists_opposite_positive_morse_radial_branch
    {u : ℝ} (hu : f p < u)
    (hLim : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p)) (hne : x ≠ p) :
    ∃ (y : M) (t r : ℝ) (v : V), 0 < r ∧ ‖v‖ = 1 ∧
      f y ∈ Ioo (f p) u ∧ f (Φ (x, t)) = f y ∧ Φ (x, t) ≠ y ∧
      y = c.symm (0, -(r • v)) ∧ Φ (x, t) = c.symm (0, r • v) ∧
      Tendsto (fun s => Φ (y, s)) atBot (𝓝 p) ∧
      ∀ d ∈ Ioo 0 r,
        ((0 : E), d • v) ∈ c.target ∧ ((0 : E), -(d • v)) ∈ c.target ∧
        (∃ s, Φ (x, s) = c.symm (0, d • v)) ∧
        ∃ s, Φ (y, s) = c.symm (0, -(d • v)) := by
  obtain ⟨ρ, v, hρ, hv, hEnd⟩ :=
    exists_morse_connecting_orbit_positive_radial_end c Φ hZero hAdd hU hUS hModel hpU h₀ hLim hne
  obtain ⟨S, hS, _, hDisk⟩ :=
    exists_morseGradientFlow_stable_unstable_disks c (hUS hpU) h₀ Φ hU hpU hUS hModel
  have hCenter : (0 : E × V) ∈ c.target := h₀ ▸ c.map_source (hUS hpU)
  obtain ⟨R, hR, hBall⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds hCenter)
  obtain ⟨r, hr, hrρ, hrS, hrR, hrg⟩ := exists_small_radial_branch_radius hρ hS hR (sub_pos.mpr hu)
  let w := r • v
  have hw : ‖w‖ = r := by rw [show w = r • v from rfl, norm_smul, Real.norm_of_nonneg hr.le, hv, mul_one]
  have hPlus : (0, w) ∈ c.target ∧ ∃ t, Φ (x, t) = c.symm (0, w) := hEnd r ⟨hr, hrρ⟩
  have hMinus : ((0 : E), -w) ∈ c.target := by
    apply hBall
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, norm_neg, hw, max_eq_right hr.le]
    exact hrR
  obtain ⟨hPlus, t, ht⟩ := hPlus
  let y := c.symm (0, -w)
  have hy : f y = f p + r ^ 2 := by
    change f (c.symm (0, -w)) = _
    rw [hHeight _ (c.map_target hMinus), c.right_inv hMinus]
    simp [quadraticMorseFunction, hw]
  have hx : f (Φ (x, t)) = f p + r ^ 2 := by
    rw [ht, hHeight _ (c.map_target hPlus), c.right_inv hPlus]
    simp [quadraticMorseFunction, hw]
  refine ⟨y, t, r, v, hr, hv, ⟨hy ▸ lt_add_of_pos_right _ (sq_pos_of_pos hr), by rw [hy]; linarith⟩,
    hx.trans hy.symm, ?_, rfl, ht, (hDisk (-w) (by rwa [norm_neg, hw])).2, ?_⟩
  · intro he
    rw [ht] at he
    have hAxes : ((0 : E), w) = (0, -w) := c.symm.injOn hPlus hMinus he
    exact radial_vector_ne_negative (norm_pos_iff.mp (hw.symm ▸ hr)) (congrArg Prod.snd hAxes)
  · intro d hd
    obtain ⟨hPlus', hs⟩ := hEnd d ⟨hd.1, hd.2.trans hrρ⟩
    have hn : ‖d • v‖ = d := by simp [norm_smul, Real.norm_of_nonneg hd.1.le, hv]
    have hMinus' : ((0 : E), -(d • v)) ∈ c.target := by
      apply hBall
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, norm_neg, hn, max_eq_right hd.1.le]
      exact hd.2.trans hrR
    let s := Real.log (d / r)
    have hs' : s ≤ 0 := Real.log_nonpos (div_nonneg hd.1.le hr.le) ((div_le_one hr).2 hd.2.le)
    have he := (hDisk (-w) (by rwa [norm_neg, hw])).1 s hs'
    have hScale : Real.exp s • (-w) = -(d • v) := by
      rw [show Real.exp s = d / r from Real.exp_log (div_pos hd.1 hr)]
      rw [smul_neg, show w = r • v from rfl, smul_smul, div_mul_cancel₀ d hr.ne']
    exact ⟨hPlus', hMinus', hs, s, (he.trans (congrArg (fun z : V => c.symm (0, z)) hScale))⟩

include hZero hAdd hU hUS hModel hpU h₀ hHeight in
/-- The opposite incoming radial branch converges to the
same upper critical point in forward time. Its anchor on
a nearby regular level differs from the connecting point. -/
theorem exists_opposite_negative_morse_radial_branch
    {l : ℝ} (hl : l < f p)
    (hLim : Tendsto (fun t => Φ (x, t)) atTop (𝓝 p)) (hne : x ≠ p) :
    ∃ (y : M) (t r : ℝ) (v : E), 0 < r ∧ ‖v‖ = 1 ∧
      f y ∈ Ioo l (f p) ∧ f (Φ (x, t)) = f y ∧ Φ (x, t) ≠ y ∧
      y = c.symm (-(r • v), 0) ∧ Φ (x, t) = c.symm (r • v, 0) ∧
      Tendsto (fun s => Φ (y, s)) atTop (𝓝 p) ∧
      ∀ d ∈ Ioo 0 r,
        (d • v, (0 : V)) ∈ c.target ∧ (-(d • v), (0 : V)) ∈ c.target ∧
        (∃ s, Φ (x, s) = c.symm (d • v, 0)) ∧
        ∃ s, Φ (y, s) = c.symm (-(d • v), 0) := by
  obtain ⟨ρ, v, hρ, hv, hEnd⟩ :=
    exists_morse_connecting_orbit_negative_radial_end c Φ hZero hAdd hU hUS hModel hpU h₀ hLim hne
  obtain ⟨S, hS, hDisk, _⟩ :=
    exists_morseGradientFlow_stable_unstable_disks c (hUS hpU) h₀ Φ hU hpU hUS hModel
  have hCenter : (0 : E × V) ∈ c.target := h₀ ▸ c.map_source (hUS hpU)
  obtain ⟨R, hR, hBall⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds hCenter)
  obtain ⟨r, hr, hrρ, hrS, hrR, hrg⟩ := exists_small_radial_branch_radius hρ hS hR (sub_pos.mpr hl)
  let w := r • v
  have hw : ‖w‖ = r := by rw [show w = r • v from rfl, norm_smul, Real.norm_of_nonneg hr.le, hv, mul_one]
  have hPlus : (w, 0) ∈ c.target ∧ ∃ t, Φ (x, t) = c.symm (w, 0) := hEnd r ⟨hr, hrρ⟩
  have hMinus : (-w, (0 : V)) ∈ c.target := by
    apply hBall
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, norm_neg, hw, max_eq_left hr.le]
    exact hrR
  obtain ⟨hPlus, t, ht⟩ := hPlus
  let y := c.symm (-w, 0)
  have hy : f y = f p - r ^ 2 := by
    change f (c.symm (-w, 0)) = _
    rw [hHeight _ (c.map_target hMinus), c.right_inv hMinus]
    simp [quadraticMorseFunction, hw, sub_eq_add_neg]
  have hx : f (Φ (x, t)) = f p - r ^ 2 := by
    rw [ht, hHeight _ (c.map_target hPlus), c.right_inv hPlus]
    simp [quadraticMorseFunction, hw, sub_eq_add_neg]
  refine ⟨y, t, r, v, hr, hv, ⟨by rw [hy]; linarith, hy ▸ sub_lt_self _ (sq_pos_of_pos hr)⟩,
    hx.trans hy.symm, ?_, rfl, ht, (hDisk (-w) (by rwa [norm_neg, hw])).2, ?_⟩
  · intro he
    rw [ht] at he
    have hAxes : (w, (0 : V)) = (-w, 0) := c.symm.injOn hPlus hMinus he
    exact radial_vector_ne_negative (norm_pos_iff.mp (hw.symm ▸ hr)) (congrArg Prod.fst hAxes)
  · intro d hd
    obtain ⟨hPlus', hs⟩ := hEnd d ⟨hd.1, hd.2.trans hrρ⟩
    have hn : ‖d • v‖ = d := by simp [norm_smul, Real.norm_of_nonneg hd.1.le, hv]
    have hMinus' : (-(d • v), (0 : V)) ∈ c.target := by
      apply hBall
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, norm_neg, hn, max_eq_left hd.1.le]
      exact hd.2.trans hrR
    let s := Real.log (d / r)
    have hs' : s ≤ 0 := Real.log_nonpos (div_nonneg hd.1.le hr.le) ((div_le_one hr).2 hd.2.le)
    have he := (hDisk (-w) (by rwa [norm_neg, hw])).1 (-s) (neg_nonneg.mpr hs')
    have hScale : Real.exp (- -s) • (-w) = -(d • v) := by
      rw [neg_neg, show Real.exp s = d / r from Real.exp_log (div_pos hd.1 hr)]
      rw [smul_neg, show w = r • v from rfl, smul_smul, div_mul_cancel₀ d hr.ne']
    exact ⟨hPlus', hMinus', hs, -s, (he.trans (congrArg (fun z : E => c.symm (z, 0)) hScale))⟩

end

end Uniruledness.AbelianCover
