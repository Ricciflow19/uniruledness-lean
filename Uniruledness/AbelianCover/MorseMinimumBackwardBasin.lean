import Uniruledness.AbelianCover.CountableMorseBackwardSheets
import Uniruledness.AbelianCover.CompactGradientOrbitLimits

/-! A Morse minimum has an open backward basin. Its
intersection with any closed height band containing the
minimum is path connected. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {D E V M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Subsingleton E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

/-- A neighborhood of a Morse minimum lies in its
backward basin, so the whole basin is open. -/
theorem isOpen_backward_basin_of_morse_minimum
    (c : OpenPartialHomeomorph M (E × V)) {p : M} (h₀ : c p = 0)
    (Φ : M × ℝ → M) (hΦ : Continuous Φ)
    (hZero : ∀ x, Φ (x, 0) = x) (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : E × V, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
      (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧
        c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z)) :
    IsOpen {x | Tendsto (fun t => Φ (x, t)) atBot (𝓝 p)} := by
  obtain ⟨r, hr, _, hu⟩ := exists_morseGradientFlow_stable_unstable_disks c (hUS hpU) h₀
    Φ hU hpU hUS hModel
  let B := c.source ∩ ((Prod.snd ∘ c) ⁻¹' ball (0 : V) r)
  have hB : IsOpen B := (continuous_snd.comp_continuousOn c.continuousOn).isOpen_inter_preimage
    c.open_source isOpen_ball
  have hpB : p ∈ B := ⟨hUS hpU, by
    change (c p).2 ∈ ball (0 : V) r
    rw [h₀]
    exact mem_ball_self hr⟩
  have hLim (x : M) (hx : x ∈ B) : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p) := by
    have hxEq : c x = (0, (c x).2) := Prod.ext (Subsingleton.elim _ _) rfl
    have hxInv : c.symm (0, (c x).2) = x := hxEq ▸ c.left_inv hx.1
    rw [← hxInv]
    exact (hu (c x).2 (mem_ball_zero_iff.mp hx.2)).2
  have hSet : {x | Tendsto (fun t => Φ (x, t)) atBot (𝓝 p)} =
      ⋃ s : ℝ, (fun x => Φ (x, s)) ⁻¹' B := by
    ext x
    constructor
    · intro hx
      have hh := hx.eventually (hB.eventually_mem hpB)
      obtain ⟨t, ht⟩ := hh.exists
      exact mem_iUnion.mpr ⟨t, ht⟩
    · intro hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      have hh := tendsto_atBot_orbit_of_time_shift Φ hAdd (hLim _ hs) (-s)
      rwa [← hAdd, add_neg_cancel, hZero] at hh
  rw [hSet]
  exact isOpen_iUnion fun _ => hB.preimage (hΦ.comp (continuous_id.prodMk continuous_const))

/-- A backward orbit converging to a point extends
continuously to a path from that point. -/
theorem exists_path_in_closed_height_band_of_backward_orbit_limit
    (f : M → ℝ) (hf : Continuous f) (Φ : M × ℝ → M) (hΦ : Continuous Φ)
    (hZero : ∀ x, Φ (x, 0) = x)
    (hMono : ∀ x, Monotone (fun t => f (Φ (x, t))))
    {x p : M} (hLim : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p))
    {a b : ℝ} (hp : f p ∈ Icc a b) (hx : f x ∈ Icc a b) :
    ∃ γ : Path (⟨p, hp⟩ : ↥(f ⁻¹' Icc a b)) ⟨x, hx⟩,
      ∀ t, (γ t).val = p ∨ ∃ s ≤ 0, (γ t).val = Φ (x, s) := by
  classical
  let g (t : ↥unitInterval) := if t.val = 0 then p else Φ (x, Real.log t.val)
  have hTime : Tendsto (fun t : ↥unitInterval => Real.log t.val) (𝓝[≠] (0 : ↥unitInterval)) atBot := by
    apply Real.tendsto_log_nhdsGT_zero.comp
    have hVal : Tendsto (Subtype.val : ↥unitInterval → ℝ) (𝓝[≠] (0 : ↥unitInterval)) (𝓝 0) :=
      continuous_subtype_val.continuousAt.continuousWithinAt
    refine tendsto_nhdsWithin_iff.mpr ⟨hVal, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact lt_of_le_of_ne t.property.1 (fun he => ht (Subtype.ext he.symm))
  have hCont : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases ht : t.val = 0
    · have ht' : t = 0 := Subtype.ext ht
      subst t
      rw [continuousAt_iff_punctured_nhds, show g 0 = p from ite_eq_left rfl]
      apply (hLim.comp hTime).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      change Φ (x, Real.log t.val) = g t
      rw [show g t = Φ (x, Real.log t.val) from ite_eq_right (fun h => ht (Subtype.ext h))]
    · have hlog : ContinuousAt (fun s : ↥unitInterval => Real.log s.val) t :=
        (Real.continuousAt_log ht).comp continuous_subtype_val.continuousAt
      have hLoc : ContinuousAt (fun s : ↥unitInterval => Φ (x, Real.log s.val)) t :=
        hΦ.continuousAt.comp (continuousAt_const.prodMk hlog)
      apply hLoc.congr
      filter_upwards [continuous_subtype_val.continuousAt.eventually_ne ht] with s hs
      exact (ite_eq_right hs).symm
  have hP (s : ℝ) : f p ≤ f (Φ (x, s)) :=
    le_of_tendsto ((hf.tendsto p).comp hLim) ((eventually_le_atBot s).mono fun _ ht => hMono x ht)
  have hStay (t : ↥unitInterval) : g t ∈ f ⁻¹' Icc a b := by
    by_cases h : t.val = 0
    · rw [show g t = p from ite_eq_left h]
      exact hp
    · rw [show g t = Φ (x, Real.log t.val) from ite_eq_right h]
      have hlog := Real.log_nonpos t.property.1 t.property.2
      have hEnd : f (Φ (x, 0)) ≤ b := by rw [hZero]; exact hx.2
      exact ⟨hp.1.trans (hP _), (hMono x hlog).trans hEnd⟩
  refine ⟨{
    toContinuousMap := ⟨fun t => ⟨g t, hStay t⟩, hCont.subtype_mk _⟩
    source' := Subtype.ext (ite_eq_left rfl)
    target' := Subtype.ext ?_ }, ?_⟩
  · change g 1 = x
    rw [show g 1 = Φ (x, Real.log 1) from ite_eq_right one_ne_zero, Real.log_one, hZero]
  · intro t
    by_cases h : t.val = 0
    · exact Or.inl (ite_eq_left h)
    · exact Or.inr ⟨Real.log t.val, Real.log_nonpos t.property.1 t.property.2, ite_eq_right h⟩

end

end Uniruledness.AbelianCover
