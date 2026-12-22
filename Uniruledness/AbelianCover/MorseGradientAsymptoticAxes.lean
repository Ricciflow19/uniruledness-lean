import Uniruledness.AbelianCover.MorseGradientChartOrbit
import Uniruledness.AbelianCover.GradientOrbitLimitTransport

/-! An ambient trajectory converging to a Morse critical point
eventually lies on the corresponding axis of the exact
quadratic chart. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E V M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace M]

/-- The backward model trajectories converging to the origin
are exactly the positive coordinate axis. -/
theorem tendsto_quadraticMorseGradientFlow_atBot_iff (z : E × V) :
    Tendsto (fun t => quadraticMorseGradientFlow t z) atBot (𝓝 0) ↔ z.1 = 0 := by
  constructor
  · intro h
    by_contra hz
    have h₀ := (continuous_norm.comp continuous_fst).continuousAt.tendsto.comp h
    have h₁ : Tendsto (fun t : ℝ => ‖(quadraticMorseGradientFlow t z).1‖) atBot atTop := by
      simpa only [quadraticMorseGradientFlow, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Function.comp_def] using
        (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).atTop_mul_const (norm_pos_iff.mpr hz)
    exact not_tendsto_atTop_of_tendsto_nhds h₀ h₁
  · intro hz
    have h₀ : Tendsto (fun _ : ℝ => (0 : E)) atBot (𝓝 0) := tendsto_const_nhds
    have h₁ : Tendsto (fun t : ℝ => Real.exp t • z.2) atBot (𝓝 (0 : V)) := by
      simpa using Real.tendsto_exp_atBot.smul_const z.2
    change Tendsto (fun t => quadraticMorseGradientFlow t z) atBot (𝓝 ((0 : E), (0 : V)))
    simpa only [quadraticMorseGradientFlow, hz, smul_zero] using h₀.prodMk_nhds h₁

variable (c : OpenPartialHomeomorph M (E × V)) (Φ : M × ℝ → M)
  (hZero : ∀ x, Φ (x, 0) = x) (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
  {U : Set M} (hU : IsOpen U) (hUS : U ⊆ c.source)
  (hModel : ∀ z : E × V, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
    (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧
      c.symm (quadraticMorseGradientFlow t z) ∈ U) →
    ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z))
  {x p : M} (hpU : p ∈ U) (h₀ : c p = 0)

include hZero hAdd hU hUS hModel hpU h₀ in
/-- A trajectory converging to the chart center in forward
time eventually has zero positive coordinate. -/
theorem eventually_morseGradientFlow_on_negative_axis
    (hLim : Tendsto (fun t => Φ (x, t)) atTop (𝓝 p)) :
    ∀ᶠ t in atTop, (c (Φ (x, t))).2 = 0 := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hLim.eventually (hU.eventually_mem hpU))
  have hc : ContinuousAt c p := c.continuousOn.continuousAt
    (c.open_source.mem_nhds (hUS hpU))
  filter_upwards [eventually_ge_atTop T] with t ht
  let y := Φ (x, t)
  have hStay (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : Φ (y, s) ∈ U := by
    rw [← hAdd]
    exact hT _ (ht.trans (le_add_of_nonneg_right hs))
  have hEq := morseGradientFlow_chart_eq_quadratic_of_stays c Φ hZero hAdd hU hUS hModel
    y (convex_Ici (0 : ℝ)) (mem_Ici.mpr le_rfl) hStay
  have hY := hc.tendsto.comp (tendsto_atTop_orbit_of_time_shift Φ hAdd hLim t)
  have hY' : Tendsto (fun s => c (Φ (y, s))) atTop (𝓝 0) := h₀ ▸ hY
  exact (tendsto_quadraticMorseGradientFlow_atTop_iff (c y)).mp
    (hY'.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs => hEq s hs))

include hZero hAdd hU hUS hModel hpU h₀ in
/-- A trajectory converging to the chart center in backward
time eventually has zero negative coordinate. -/
theorem eventually_morseGradientFlow_on_positive_axis
    (hLim : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p)) :
    ∀ᶠ t in atBot, (c (Φ (x, t))).1 = 0 := by
  obtain ⟨T, hT⟩ := eventually_atBot.mp (hLim.eventually (hU.eventually_mem hpU))
  have hc : ContinuousAt c p := c.continuousOn.continuousAt
    (c.open_source.mem_nhds (hUS hpU))
  filter_upwards [eventually_le_atBot T] with t ht
  let y := Φ (x, t)
  have hStay (s : ℝ) (hs : s ∈ Iic (0 : ℝ)) : Φ (y, s) ∈ U := by
    rw [← hAdd]
    exact hT _ ((add_le_of_nonpos_right hs).trans ht)
  have hEq := morseGradientFlow_chart_eq_quadratic_of_stays c Φ hZero hAdd hU hUS hModel
    y (convex_Iic (0 : ℝ)) (mem_Iic.mpr le_rfl) hStay
  have hY := hc.tendsto.comp (tendsto_atBot_orbit_of_time_shift Φ hAdd hLim t)
  have hY' : Tendsto (fun s => c (Φ (y, s))) atBot (𝓝 0) := h₀ ▸ hY
  exact (tendsto_quadraticMorseGradientFlow_atBot_iff (c y)).mp
    (hY'.congr' ((eventually_le_atBot (0 : ℝ)).mono fun s hs => hEq s hs))

end

end Uniruledness.AbelianCover
