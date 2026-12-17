import Uniruledness.AbelianCover.MorseSingleValueReordering
import Uniruledness.AbelianCover.ProperMorseReorderingByDimension

/-! A flow-preserving change of Morse height preserves
the unique connecting orbit and its quadratic charts. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D M E V : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev J (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev R := J ℝ

/-- If two heights differ by a constant near a Morse
point, its original chart restricts to a quadratic chart
for the new height with the same local gradient field. -/
theorem exists_restricted_morse_chart_of_add_constant_germ
    (f g : M → ℝ) (W : ∀ x : M, TangentSpace (J D) x)
    (c : OpenPartialHomeomorph M (E × V)) {p : M}
    (hc : ContMDiffOn (J D) (J (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (J (E × V)) (J D) ∞ c.symm c.target)
    (h₀ : c p = 0)
    (hHeight : ∀ x ∈ c.source, f x = f p + quadraticMorseFunction (c x))
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hUS : U ⊆ c.source)
    (hMatch : ∀ x ∈ U, W x = morseChartGradientField c x)
    (he : ∃ s : ℝ, g =ᶠ[𝓝 p] fun x => f x + s) :
    ∃ (c' : OpenPartialHomeomorph M (E × V)) (U' : Set M),
      ContMDiffOn (J D) (J (E × V)) ∞ c' c'.source ∧
      ContMDiffOn (J (E × V)) (J D) ∞ c'.symm c'.target ∧ c' p = 0 ∧
      (∀ x ∈ c'.source, g x = g p + quadraticMorseFunction (c' x)) ∧
      IsOpen U' ∧ p ∈ U' ∧ U' ⊆ c'.source ∧ ∀ x ∈ U', W x = morseChartGradientField c' x := by
  obtain ⟨s, hs⟩ := he
  obtain ⟨O, hOEq, hO, hpO⟩ := mem_nhds_iff.mp hs
  let c' := c.restrOpen O hO
  let U' := U ∩ O
  refine ⟨c', U', hc.mono inter_subset_left, hci.mono inter_subset_left, h₀,
    ?_, hU.inter hO, ⟨hpU, hpO⟩, fun x hx => ⟨hUS hx.1, hx.2⟩, fun x hx => hMatch x hx.1⟩
  intro x hx
  change g x = g p + quadraticMorseFunction (c x)
  rw [hOEq hx.2, hOEq hpO]
  change f x + s = f p + s + quadraticMorseFunction (c x)
  rw [hHeight x hx.1]
  ring

set_option maxHeartbeats 6700000 in
/-- A unique connection at an intermediate level of one
height has a unique point at each intermediate transverse
level of another height sharing the flow. -/
theorem exists_unique_connection_at_new_height_level_of_common_flow
    (f g : M → ℝ) (hf : Continuous f) (hg : ContMDiff (J D) R ∞ g)
    (W : ∀ x : M, TangentSpace (J D) x)
    (Φ : M × ℝ → M) (hΦ : Continuous Φ)
    (hZero : ∀ x, Φ (x, 0) = x) (hFlow : ∀ x, IsMIntegralCurve (I := J D) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (J D) R g x (W x))
    {p q : M} {s t : ℝ} (hs : s ∈ Ioo (f p) (f q)) (ht : t ∈ Ioo (g p) (g q))
    (hSlope : ∀ x, g x = t → (0 : ℝ) < mfderiv (J D) R g x (W x))
    (hUnique : ∃! x, f x = s ∧ Tendsto (fun w => Φ (x, w)) atBot (𝓝 p) ∧
      Tendsto (fun w => Φ (x, w)) atTop (𝓝 q)) :
    ∃! x, g x = t ∧ Tendsto (fun w => Φ (x, w)) atBot (𝓝 p) ∧
      Tendsto (fun w => Φ (x, w)) atTop (𝓝 q) := by
  obtain ⟨x, ⟨hx, hxP, hxQ⟩, hxUnique⟩ := hUnique
  obtain ⟨v, hv⟩ := exists_orbit_hit_between_limit_heights g hg.continuous Φ hΦ ht.1 ht.2 hxP hxQ
  refine ⟨Φ (x, v), ⟨hv, tendsto_atBot_orbit_of_time_shift Φ hAdd hxP v,
    tendsto_atTop_orbit_of_time_shift Φ hAdd hxQ v⟩, ?_⟩
  rintro y ⟨hy, hyP, hyQ⟩
  obtain ⟨w, hw⟩ := exists_orbit_hit_between_limit_heights f hf Φ hΦ hs.1 hs.2 hyP hyQ
  have hBack : Φ (y, w) = x := hxUnique _ ⟨hw, tendsto_atBot_orbit_of_time_shift Φ hAdd hyP w,
    tendsto_atTop_orbit_of_time_shift Φ hAdd hyQ w⟩
  have hyEq : Φ (x, -w) = y := by rw [← hBack, ← hAdd, add_neg_cancel, hZero]
  have hTime : -w = v := eq_orbit_times_of_same_regular_height g hg W Φ hFlow hNonneg hSlope x
    ((congrArg g hyEq).trans hy) hv
  exact hyEq.symm.trans (congrArg (fun t => Φ (x, t)) hTime)

end

end Uniruledness.AbelianCover
