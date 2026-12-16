import Uniruledness.AbelianCover.MorseFlowOrbitMeetsLocalSphere
import Uniruledness.AbelianCover.SmoothTransverseFlowHeight

/-! The descending sphere of an index-one Morse point
has two points. When precisely one goes back to a given
minimum, it determines the unique connecting orbit at
the intermediate regular section. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D E V M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

/-- Two points on a positive-radius sphere in a real
line agree or are antipodal. -/
theorem sphere_point_eq_or_eq_neg_in_finrank_one
    (hDim : finrank ℝ E = 1) {r : ℝ} (hr : 0 < r)
    (u v : sphere (0 : E) r) : v.val = u.val ∨ v.val = -u.val := by
  have hu := mem_sphere_zero_iff_norm.mp u.property
  have hv := mem_sphere_zero_iff_norm.mp v.property
  have hu₀ : u.val ≠ 0 := norm_pos_iff.mp (hu.symm ▸ hr)
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hDim hu₀ v.val
  have hA : |a| = 1 := by
    have h := congrArg norm ha
    rw [norm_smul, Real.norm_eq_abs, hu, hv] at h
    nlinarith
  rcases eq_or_eq_neg_of_abs_eq hA with h | h
  · exact Or.inl (by rw [← ha, h, one_smul])
  · exact Or.inr (by rw [← ha, h, neg_one_smul])

set_option maxHeartbeats 9600000 in
/-- When the two descending branches of an index-one
point have different backward limits, the branch toward
a chosen lower point is the unique connection at the
regular height of the small descending sphere. -/
theorem exists_unique_index_one_morse_connection_of_distinct_branches
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞ (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x) (hFlow : ∀ x, IsMIntegralCurve (I := Model D) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model D) R f x (W x))
    (c : OpenPartialHomeomorph M (E × V)) {p q : M} (hq₀ : c q = 0)
    {U : Set M} (hU : IsOpen U) (hqU : q ∈ U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : E × V, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
      (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧ c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z))
    (hDim : finrank ℝ E = 1)
    {r R₀ l : ℝ} (hr : 0 < r) (hrR : r < R₀) (hl : l < f q)
    (hBall : ∀ z ∈ ball (0 : E × V) R₀, z ∈ c.target ∧ c.symm z ∈ U)
    (hLevel : ∀ u : sphere (0 : E) r, f (c.symm (u.val, 0)) = l)
    (hSlope : ∀ x, f x = l → (0 : ℝ) < mfderiv (Model D) R f x (W x))
    (u v : sphere (0 : E) r)
    (hu₀ : Tendsto (fun t => Φ (c.symm (u.val, 0), t)) atBot (𝓝 p))
    (hu₁ : Tendsto (fun t => Φ (c.symm (u.val, 0), t)) atTop (𝓝 q))
    (hv : ¬ Tendsto (fun t => Φ (c.symm (v.val, 0), t)) atBot (𝓝 p)) :
    ∃! x, f x = l ∧ Tendsto (fun t => Φ (x, t)) atBot (𝓝 p) ∧
      Tendsto (fun t => Φ (x, t)) atTop (𝓝 q) := by
  let z := c.symm (u.val, (0 : V))
  have huv : u.val ≠ v.val := by
    intro h
    apply hv
    rw [← h]
    exact hu₀
  have hvNeg : v.val = -u.val :=
    (sphere_point_eq_or_eq_neg_in_finrank_one hDim hr u v).resolve_left huv.symm
  refine ⟨z, ⟨hLevel u, hu₀, hu₁⟩, ?_⟩
  rintro x ⟨hxL, hxP, hxQ⟩
  have hxNe : x ≠ q := fun h => hl.ne (hxL.symm.trans (congrArg f h))
  obtain ⟨t, w, hW'⟩ := exists_morseGradientFlow_meets_negative_sphere
    c Φ hZero hAdd hU hUS hModel hqU hq₀ hxQ hxNe hr hrR hBall
  have hHt : f (Φ (x, t)) = l := (congrArg f hW').trans (hLevel w)
  have hH₀ : f (Φ (x, 0)) = l := by rw [hZero, hxL]
  have hD : (x, l) ∈ transverseFlowHeightDomain f W Φ := ⟨0, hH₀, hSlope _ hH₀⟩
  obtain ⟨_, τ, _, hHit, _⟩ :=
    exists_smooth_transverse_flow_height_time f hf W hW Φ hΦ hZero hFlow hAdd hNonneg
  have ht : t = 0 := ((hHit _ hD).2.2 t hHt).trans ((hHit _ hD).2.2 0 hH₀).symm
  rw [ht, hZero] at hW'
  rcases sphere_point_eq_or_eq_neg_in_finrank_one hDim hr u w with hw | hw
  · rw [hW', hw]
  · have he : x = c.symm (v.val, 0) := by rw [hW', hw, hvNeg]
    exact (hv (he ▸ hxP)).elim

/-- The two small negative-sphere points of an index-one
critical point account for every forward-convergent orbit
through their regular level. -/
theorem mem_index_one_negative_sphere_of_forward_limit_at_common_height
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (Φ : M × ℝ → M) (hZero : ∀ x, Φ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model D) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model D) R f x (W x))
    (c : OpenPartialHomeomorph M (E × V)) {q : M} (hq₀ : c q = 0)
    {U : Set M} (hU : IsOpen U) (hqU : q ∈ U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : E × V, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
      (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧ c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z))
    (hDim : finrank ℝ E = 1)
    {r R₀ l : ℝ} (hr : 0 < r) (hrR : r < R₀) (hl : l < f q)
    (hBall : ∀ z ∈ ball (0 : E × V) R₀, z ∈ c.target ∧ c.symm z ∈ U)
    (hLevel : ∀ u : sphere (0 : E) r, f (c.symm (u.val, 0)) = l)
    (hSlope : ∀ x, f x = l → (0 : ℝ) < mfderiv (Model D) R f x (W x))
    (u : sphere (0 : E) r) {x : M} (hx : f x = l)
    (hQ : Tendsto (fun t => Φ (x, t)) atTop (𝓝 q)) :
    x = c.symm (u.val, 0) ∨ x = c.symm (-u.val, 0) := by
  have hxNe : x ≠ q := fun h => hl.ne (hx.symm.trans (congrArg f h))
  obtain ⟨t, w, hw⟩ := exists_morseGradientFlow_meets_negative_sphere
    c Φ hZero hAdd hU hUS hModel hqU hq₀ hQ hxNe hr hrR hBall
  have ht : t = 0 := eq_orbit_times_of_same_regular_height f hf W Φ hFlow hNonneg hSlope x
    ((congrArg f hw).trans (hLevel w)) (by rw [hZero, hx])
  rw [ht, hZero] at hw
  rcases sphere_point_eq_or_eq_neg_in_finrank_one hDim hr u w with h | h
  · exact Or.inl (hw.trans (congrArg (fun v : E => c.symm (v, 0)) h))
  · exact Or.inr (hw.trans (congrArg (fun v : E => c.symm (v, 0)) h))

end

end Uniruledness.AbelianCover
