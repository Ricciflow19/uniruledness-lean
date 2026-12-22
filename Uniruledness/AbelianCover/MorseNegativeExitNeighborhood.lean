import Uniruledness.AbelianCover.MorseFlowOrbitMeetsLocalSphere
import Uniruledness.AbelianCover.MorseGradientStableDisks

/-! An open neighborhood of a Morse descending sphere
captures all nearby backward trajectories off the basin
of the critical point. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E V M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace M]

/-- Points sufficiently close to a Morse point either
converge backward to it, or leave the chart in backward
time through any prescribed neighborhood of the small
negative sphere. -/
theorem exists_open_morse_negative_exit_neighborhood
    (c : OpenPartialHomeomorph M (E × V)) (Φ : M × ℝ → M)
    {p : M} (h₀ : c p = 0)
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : E × V, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
      (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧
        c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z))
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hBall : ∀ z ∈ ball (0 : E × V) R, z ∈ c.target ∧ c.symm z ∈ U)
    {N : Set M} (hN : IsOpen N) (hNeg : ∀ u ∈ sphere (0 : E) r, c.symm (u, 0) ∈ N) :
    ∃ O : Set M, IsOpen O ∧ p ∈ O ∧ ∀ x ∈ O,
      Tendsto (fun t => Φ (x, t)) atBot (𝓝 p) ∨ ∃ t < 0, Φ (x, t) ∈ N := by
  let T := c.target ∩ c.symm ⁻¹' N
  have hT : IsOpen T := c.continuousOn_symm.isOpen_inter_preimage c.open_target hN
  have hSphere : sphere (0 : E) r ×ˢ ({0} : Set V) ⊆ T := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    obtain rfl : v = 0 := hv
    have h : (u, (0 : V)) ∈ ball (0 : E × V) R := by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
        mem_sphere_zero_iff_norm.mp hu]
      exact hrR
    exact ⟨(hBall _ h).1, hNeg _ hu⟩
  obtain ⟨A, B, _, hB, hA, h0B, hAB⟩ :=
    generalized_tube_lemma (isCompact_sphere (0 : E) r) isCompact_singleton hT hSphere
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (h0B (mem_singleton _)))
  obtain ⟨ρ, hρ, _, hPos⟩ :=
    exists_morseGradientFlow_stable_unstable_disks c (hUS hpU) h₀ Φ hU hpU hUS hModel
  let s := min r (min δ ρ)
  have hs : 0 < s := lt_min hr (lt_min hδ hρ)
  let O := c.source ∩ c ⁻¹' ball (0 : E × V) s
  have hO : IsOpen O := c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball
  have hpO : p ∈ O := ⟨hUS hpU, by change c p ∈ ball 0 s; rw [h₀]; exact mem_ball_self hs⟩
  refine ⟨O, hO, hpO, fun x hx => ?_⟩
  let u := (c x).1
  let v := (c x).2
  have hNorm : max ‖u‖ ‖v‖ < s := by
    have h := mem_ball_zero_iff.mp (show c x ∈ ball (0 : E × V) s from hx.2)
    rw [Prod.norm_def] at h
    exact h
  have hu : ‖u‖ < s := (le_max_left _ _).trans_lt hNorm
  have hv : ‖v‖ < s := (le_max_right _ _).trans_lt hNorm
  have hxInv : c.symm (u, v) = x := c.left_inv hx.1
  by_cases hu₀ : u = 0
  · left
    rw [hu₀] at hxInv
    rw [← hxInv]
    exact (hPos v (hv.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2
  · right
    obtain ⟨t, ht, w, hExit, hNorm⟩ := morseGradientFlow_backward_exit_negative_radius c Φ hModel
      hr hrR hBall u v (norm_pos_iff.mpr hu₀) (hu.trans_le (min_le_left _ _))
      (hv.trans_le (min_le_left _ _))
    refine ⟨t, ht, ?_⟩
    rw [hxInv] at hExit
    rw [hExit]
    have hwB : Real.exp t • v ∈ B :=
      hδB (mem_ball_zero_iff.mpr (hNorm.trans_lt (hv.trans_le ((min_le_right _ _).trans (min_le_left _ _)))))
    exact (hAB ⟨hA w.property, hwB⟩).2

/-- Adding the backward basin of an isolated Morse point
to the orbit saturation of a neighborhood of its negative
sphere preserves openness. -/
theorem isOpen_orbit_saturation_union_morse_backward_basin
    (c : OpenPartialHomeomorph M (E × V)) (Φ : M × ℝ → M) (hΦ : Continuous Φ)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    {p : M} (h₀ : c p = 0)
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : E × V, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
      (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧
        c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z))
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hBall : ∀ z ∈ ball (0 : E × V) R, z ∈ c.target ∧ c.symm z ∈ U)
    {N : Set M} (hN : IsOpen N) (hNeg : ∀ u ∈ sphere (0 : E) r, c.symm (u, 0) ∈ N) :
    IsOpen {x | (∃ t, Φ (x, t) ∈ N) ∨ Tendsto (fun t => Φ (x, t)) atBot (𝓝 p)} := by
  obtain ⟨O, hO, hpO, hExit⟩ :=
    exists_open_morse_negative_exit_neighborhood c Φ h₀ hU hpU hUS hModel hr hrR hBall hN hNeg
  have hEq : {x | (∃ t, Φ (x, t) ∈ N) ∨ Tendsto (fun t => Φ (x, t)) atBot (𝓝 p)} =
      ⋃ t : ℝ, (fun x => Φ (x, t)) ⁻¹' (N ∪ O) := by
    ext x
    constructor
    · rintro (⟨t, ht⟩ | h)
      · exact mem_iUnion.mpr ⟨t, Or.inl ht⟩
      · obtain ⟨t, ht⟩ := (h.eventually (hO.eventually_mem hpO)).exists
        exact mem_iUnion.mpr ⟨t, Or.inr ht⟩
    · intro hx
      obtain ⟨t, ht⟩ := mem_iUnion.mp hx
      rcases ht with hn | ho
      · exact Or.inl ⟨t, hn⟩
      · rcases hExit _ ho with h | ⟨s, _, hs⟩
        · right
          have hh := tendsto_atBot_orbit_of_time_shift Φ hAdd h (-t)
          -- The flow starts at the original point after reversing time.
          have hBack : ∀ y : ℝ, Φ (Φ (Φ (x, t), -t), y) = Φ (x, y) := by
            intro y
            rw [← hAdd, ← hAdd, show t + (-t + y) = y by ring]
          exact hh.congr (fun y => hBack y)
        · exact Or.inl ⟨t + s, by rw [hAdd]; exact hs⟩
  rw [hEq]
  exact isOpen_iUnion fun _ => (hN.union hO).preimage (hΦ.comp (continuous_id.prodMk continuous_const))

end

end Uniruledness.AbelianCover
