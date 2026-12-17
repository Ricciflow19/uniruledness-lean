import Uniruledness.AbelianCover.MorseGradientAsymptoticAxes

/-! An orbit with a limiting Morse critical point crosses
each sufficiently small local sphere on the corresponding
stable or unstable axis. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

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

include hUS hModel hpU h₀ in
/-- The chart center is fixed by the matching flow. -/
theorem morseGradientFlow_fixes_chart_center (t : ℝ) : Φ (p, t) = p := by
  have hInv : c.symm (0 : E × V) = p := h₀ ▸ c.left_inv (hUS hpU)
  have hz : (0 : E × V) ∈ c.target := h₀ ▸ c.map_source (hUS hpU)
  have hDom (s : ℝ) : quadraticMorseGradientFlow s (0 : E × V) ∈ c.target ∧
      c.symm (quadraticMorseGradientFlow s (0 : E × V)) ∈ U := by
    simpa only [quadraticMorseGradientFlow, Prod.fst_zero, Prod.snd_zero, smul_zero, Prod.mk_zero_zero, hInv] using
      And.intro hz hpU
  let a := min 0 t - 1
  let b := max 0 t + 1
  have hStart : (0 : ℝ) ∈ Ioo a b := ⟨(sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _),
    (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩
  have hEnd : t ∈ Ioo a b := ⟨(sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _),
    (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩
  have he := @hModel 0 a b hStart (fun s _ => hDom s) t hEnd
  simpa only [quadraticMorseGradientFlow, Prod.fst_zero, Prod.snd_zero, smul_zero, Prod.mk_zero_zero, hInv] using he

include hZero hAdd hU hUS hModel hpU h₀ in
private theorem exists_orbit_small_chart_point_with_axis
    {L : Filter ℝ} [NeBot L] (hLim : Tendsto (fun t => Φ (x, t)) L (𝓝 p))
    {P : E × V → Prop} (hAxis : ∀ᶠ t in L, P (c (Φ (x, t))))
    (hne : x ≠ p) {r : ℝ} (hr : 0 < r) :
    ∃ t, Φ (x, t) ∈ U ∧ P (c (Φ (x, t))) ∧ 0 < ‖c (Φ (x, t))‖ ∧ ‖c (Φ (x, t))‖ < r := by
  have hc : ContinuousAt c p :=
    c.continuousOn.continuousAt (c.open_source.mem_nhds (hUS hpU))
  have hSmall : ∀ᶠ t in L, c (Φ (x, t)) ∈ ball (0 : E × V) r :=
    (hc.tendsto.comp hLim).eventually (h₀.symm ▸ isOpen_ball.eventually_mem (mem_ball_self hr))
  obtain ⟨t, htU, htP, htR⟩ :=
    ((hLim.eventually (hU.eventually_mem hpU)).and (hAxis.and hSmall)).exists
  refine ⟨t, htU, htP, norm_pos_iff.mpr ?_, mem_ball_zero_iff.mp htR⟩
  intro h
  have he : Φ (x, t) = p := c.injOn (hUS htU) (hUS hpU) (h.trans h₀.symm)
  have hf := congrArg (fun y => Φ (y, -t)) he
  rw [← hAdd, add_neg_cancel, hZero, morseGradientFlow_fixes_chart_center c Φ hUS hModel hpU h₀] at hf
  exact hne hf

private theorem exp_time_to_scaled_norm {m r R : ℝ} (hm : 0 < m) (hmr : m < r) (hrR : r < R) :
    let t := Real.log (r / m)
    let b := Real.log (R / m)
    0 < t ∧ t < b ∧ Real.exp t * m = r ∧ ∀ s < b, Real.exp s * m < R := by
  have hr : 0 < r := hm.trans hmr
  have hR : 0 < R := hr.trans hrR
  have htm : Real.exp (Real.log (r / m)) = r / m := Real.exp_log (div_pos hr hm)
  have hbm : Real.exp (Real.log (R / m)) = R / m := Real.exp_log (div_pos hR hm)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Real.exp_lt_exp.mp
    rw [Real.exp_zero, htm]
    exact (lt_div_iff₀ hm).mpr (by simpa using hmr)
  · apply Real.exp_lt_exp.mp
    rw [htm, hbm]
    exact div_lt_div_of_pos_right hrR hm
  · rw [htm, div_mul_cancel₀ _ hm.ne']
  · intro s hs
    have he := Real.exp_lt_exp.mpr hs
    rw [hbm] at he
    exact (lt_div_iff₀ hm).mp he

include hZero hAdd hU hUS hModel hpU h₀ in
/-- Any nonconstant trajectory with backward limit at the
center crosses the small positive sphere, while still in
the region where the flow is quadratic. -/
theorem exists_morseGradientFlow_meets_positive_sphere
    (hLim : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p)) (hne : x ≠ p)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hBall : ∀ z ∈ ball (0 : E × V) R, z ∈ c.target ∧ c.symm z ∈ U) :
    ∃ (t : ℝ) (v : sphere (0 : V) r), Φ (x, t) = c.symm (0, v.val) := by
  have hAxis := eventually_morseGradientFlow_on_positive_axis c Φ hZero hAdd hU hUS hModel hpU h₀ hLim
  obtain ⟨t, htU, ht₀, hNorm, htR⟩ :=
    exists_orbit_small_chart_point_with_axis c Φ hZero hAdd hU hUS hModel hpU h₀ hLim (P := fun z => z.1 = 0) hAxis hne hr
  let z := c (Φ (x, t))
  let v := z.2
  have hv : z = ((0 : E), v) := Prod.ext ht₀ rfl
  have hNormV : ‖z‖ = ‖v‖ := by rw [hv, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v)]
  have hv₀ : 0 < ‖v‖ := hNormV ▸ hNorm
  have hvr : ‖v‖ < r := hNormV ▸ htR
  let s := Real.log (r / ‖v‖)
  let b := Real.log (R / ‖v‖)
  obtain ⟨hs, hsb, hScale, hBounds⟩ := exp_time_to_scaled_norm hv₀ hvr hrR
  have hModelNorm (w : ℝ) : ‖quadraticMorseGradientFlow w z‖ = Real.exp w * ‖v‖ := by
    rw [hv]
    simp [quadraticMorseGradientFlow, Prod.norm_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_nonneg (Real.exp_pos _).le (norm_nonneg v)]
  have hb : 0 < b := hs.trans hsb
  have hDom (w : ℝ) (hw : w ∈ Ioo (-1 : ℝ) b) :
      quadraticMorseGradientFlow w z ∈ c.target ∧ c.symm (quadraticMorseGradientFlow w z) ∈ U :=
    hBall _ (mem_ball_zero_iff.mpr ((hModelNorm w).trans_lt (hBounds w hw.2)))
  have he := @hModel z (-1) b ⟨by norm_num, hb⟩ hDom s ⟨(by norm_num : (-1 : ℝ) < 0).trans hs, hsb⟩
  have hvR : ‖Real.exp s • v‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hScale
  refine ⟨t + s, ⟨Real.exp s • v, mem_sphere_zero_iff_norm.mpr hvR⟩, ?_⟩
  rw [hAdd, ← show c.symm z = Φ (x, t) from c.left_inv (hUS htU), he, hv]
  simp [quadraticMorseGradientFlow]

include hZero hAdd hU hUS hModel hpU h₀ in
/-- Any nonconstant trajectory with forward limit at the
center crosses the small negative sphere, while still in
the region where the flow is quadratic. -/
theorem exists_morseGradientFlow_meets_negative_sphere
    (hLim : Tendsto (fun t => Φ (x, t)) atTop (𝓝 p)) (hne : x ≠ p)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hBall : ∀ z ∈ ball (0 : E × V) R, z ∈ c.target ∧ c.symm z ∈ U) :
    ∃ (t : ℝ) (u : sphere (0 : E) r), Φ (x, t) = c.symm (u.val, 0) := by
  have hAxis := eventually_morseGradientFlow_on_negative_axis c Φ hZero hAdd hU hUS hModel hpU h₀ hLim
  obtain ⟨t, htU, ht₀, hNorm, htR⟩ :=
    exists_orbit_small_chart_point_with_axis c Φ hZero hAdd hU hUS hModel hpU h₀ hLim (P := fun z => z.2 = 0) hAxis hne hr
  let z := c (Φ (x, t))
  let u := z.1
  have hu : z = (u, (0 : V)) := Prod.ext rfl ht₀
  have hNormU : ‖z‖ = ‖u‖ := by rw [hu, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg u)]
  have hu₀ : 0 < ‖u‖ := hNormU ▸ hNorm
  have hur : ‖u‖ < r := hNormU ▸ htR
  let s := Real.log (r / ‖u‖)
  let b := Real.log (R / ‖u‖)
  obtain ⟨hs, hsb, hScale, hBounds⟩ := exp_time_to_scaled_norm hu₀ hur hrR
  have hModelNorm (w : ℝ) : ‖quadraticMorseGradientFlow w z‖ = Real.exp (-w) * ‖u‖ := by
    rw [hu]
    simp [quadraticMorseGradientFlow, Prod.norm_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_nonneg (Real.exp_pos _).le (norm_nonneg u)]
  have hb : 0 < b := hs.trans hsb
  have hDom (w : ℝ) (hw : w ∈ Ioo (-b) (1 : ℝ)) :
      quadraticMorseGradientFlow w z ∈ c.target ∧ c.symm (quadraticMorseGradientFlow w z) ∈ U :=
    hBall _ (mem_ball_zero_iff.mpr ((hModelNorm w).trans_lt (hBounds (-w) (neg_lt.mp hw.1))))
  have he := @hModel z (-b) 1 ⟨neg_lt_zero.mpr hb, zero_lt_one⟩ hDom (-s)
    ⟨neg_lt_neg hsb, (neg_lt_zero.mpr hs).trans zero_lt_one⟩
  have huR : ‖Real.exp s • u‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hScale
  refine ⟨t + -s, ⟨Real.exp s • u, mem_sphere_zero_iff_norm.mpr huR⟩, ?_⟩
  rw [hAdd, ← show c.symm z = Φ (x, t) from c.left_inv (hUS htU), he, hu]
  simp [quadraticMorseGradientFlow]

include hModel in
/-- Every nearby point off the positive axis exits through
the negative-radius cylinder in backward time. Its positive
coordinate contracts along that segment. -/
theorem morseGradientFlow_backward_exit_negative_radius
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hBall : ∀ z ∈ ball (0 : E × V) R, z ∈ c.target ∧ c.symm z ∈ U)
    (u : E) (v : V) (hu : 0 < ‖u‖) (hur : ‖u‖ < r) (hvr : ‖v‖ < r) :
    ∃ t < 0, ∃ w : sphere (0 : E) r,
      Φ (c.symm (u, v), t) = c.symm (w.val, Real.exp t • v) ∧
      ‖Real.exp t • v‖ ≤ ‖v‖ := by
  let s := Real.log (r / ‖u‖)
  let a := -Real.log (R / ‖u‖)
  let b := Real.log (R / r)
  obtain ⟨hs, hsa, hScale, hBounds⟩ := exp_time_to_scaled_norm hu hur hrR
  have ha : a < -s := neg_lt_neg hsa
  have hbExp : Real.exp b = R / r := Real.exp_log (div_pos (hr.trans hrR) hr)
  have hb : 0 < b := by
    apply Real.exp_lt_exp.mp
    rw [Real.exp_zero, hbExp]
    exact (lt_div_iff₀ hr).mpr (by simpa using hrR)
  have hDom (t : ℝ) (ht : t ∈ Ioo a b) :
      quadraticMorseGradientFlow t (u, v) ∈ c.target ∧
        c.symm (quadraticMorseGradientFlow t (u, v)) ∈ U := by
    apply hBall
    rw [mem_ball_zero_iff, quadraticMorseGradientFlow, Prod.norm_def, max_lt_iff]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine ⟨hBounds (-t) (neg_lt.mp ht.1), ?_⟩
    have hExp : Real.exp t < R / r := (Real.exp_lt_exp.mpr ht.2).trans_eq hbExp
    exact (mul_lt_mul_of_pos_left hvr (Real.exp_pos t)).trans ((lt_div_iff₀ hr).mp hExp)
  have ht : -s < 0 := neg_neg_of_pos hs
  have h := @hModel (u, v) a b ⟨ha.trans ht, hb⟩ hDom (-s) ⟨ha, ht.trans hb⟩
  have hw : Real.exp s • u ∈ sphere (0 : E) r := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hScale
  refine ⟨-s, ht, ⟨Real.exp s • u, hw⟩, ?_, ?_⟩
  · simpa only [quadraticMorseGradientFlow, neg_neg] using h
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg v) (Real.exp_le_one_iff.mpr ht.le)


end

end Uniruledness.AbelianCover
