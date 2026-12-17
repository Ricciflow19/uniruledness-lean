import Uniruledness.AbelianCover.OppositeConnectingOrbitEscape
import Mathlib.Topology.Order.Compact

/-! Escape of individual trajectories is uniform on compact
subsets away from the unique connecting trajectory. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

/-- Every point of a compact family that eventually reaches
above a height does so by one common time and with a
uniform positive height margin. -/
theorem exists_uniform_escape_of_compact_monotone_family
    {M : Type*} [TopologicalSpace M] (G : M × ℝ → ℝ) (hG : Continuous G)
    (hMono : ∀ y, Monotone (fun t => G (y, t)))
    {K : Set M} (hK : IsCompact K) {b : ℝ} (hEscape : ∀ y ∈ K, ∃ t, b < G (y, t)) :
    ∃ t ≥ 0, ∃ ε > 0, ∀ y ∈ K, b + ε ≤ G (y, t) := by
  classical
  let U (n : ℕ) := {y : M | b < G (y, n)}
  have hU (n : ℕ) : IsOpen (U n) :=
    isOpen_lt continuous_const (hG.comp (continuous_id.prodMk continuous_const))
  have hCover : K ⊆ ⋃ n, U n := by
    intro y hy
    obtain ⟨t, ht⟩ := hEscape y hy
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact mem_iUnion.mpr ⟨n, ht.trans_le (hMono y hn)⟩
  obtain ⟨N, hN⟩ := hK.elim_finite_subcover U hU hCover
  let n := N.sup id
  have hAbove (y : M) (hy : y ∈ K) : b < G (y, n) := by
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hN hy)
    obtain ⟨hmN, hmy⟩ := mem_iUnion.mp hm
    have hmn : m ≤ n := Finset.le_sup (f := id) hmN
    exact hmy.trans_le (hMono y (Nat.cast_le.mpr hmn))
  by_cases hNe : K.Nonempty
  · obtain ⟨y, hy, hMin⟩ := hK.exists_isMinOn hNe (hG.comp (continuous_id.prodMk continuous_const)).continuousOn
    refine ⟨n, Nat.cast_nonneg n, G (y, n) - b, sub_pos.mpr (hAbove y hy), ?_⟩
    intro z hz
    have he : b + (G (y, n) - b) = G (y, n) := by ring
    exact he.le.trans (hMin hz)
  · exact ⟨0, le_rfl, 1, zero_lt_one, fun y hy => (hNe ⟨y, hy⟩).elim⟩

noncomputable section

variable {D M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)
private abbrev R := Model ℝ

set_option maxHeartbeats 4100000 in
/-- Compact subsets of the two connecting sheets, excluding
their unique intersection, pass the opposite critical heights
in uniformly bounded time and by a uniform positive margin. -/
theorem exists_uniform_escape_of_compact_unique_morse_sheets
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    {x p q : M} (hx : f x ∈ Ioo (f p) (f q))
    (hPos : ∀ y, f y ∈ Ioo (f p) (f q) → (0 : ℝ) < mfderiv (Model D) R f y (W y))
    (hUnique : ∀ z, f z = f x → Tendsto (fun t => Φ (z, t)) atBot (𝓝 p) →
      Tendsto (fun t => Φ (z, t)) atTop (𝓝 q) → z = x)
    (hUpper : ∀ z, f z ∈ Ioc (f p) (f q) → mfderiv (Model D) R f z (W z) = 0 → z = q)
    (hLower : ∀ z, f z ∈ Ico (f p) (f q) → mfderiv (Model D) R f z (W z) = 0 → z = p)
    {K₀ K₁ : Set M} (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
    (hSheet₀ : ∀ z ∈ K₀, f z = f x ∧ z ≠ x ∧ Tendsto (fun t => Φ (z, t)) atBot (𝓝 p))
    (hSheet₁ : ∀ z ∈ K₁, f z = f x ∧ z ≠ x ∧ Tendsto (fun t => Φ (z, t)) atTop (𝓝 q)) :
    (∃ t ≥ 0, ∃ ε > 0, ∀ z ∈ K₀, f q + ε ≤ f (Φ (z, t))) ∧
    ∃ t ≤ 0, ∃ ε > 0, ∀ z ∈ K₁, f (Φ (z, t)) ≤ f p - ε := by
  have hMono := monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) W Φ hFlow hNonneg
  have hEscape (z : M) (hz : f z = f x) (hNe : z ≠ x) :=
    opposite_connecting_orbit_escapes f hf W Φ hΦ hZero hFlow hAdd hNonneg (hCompact (f p) (f q)) hx hPos
      hUnique hUpper hLower (s := 0) (hz.symm ▸ hx) ((congrArg f (hZero x)).trans hz.symm) (by
        rw [hZero]
        exact hNe.symm)
  constructor
  · apply exists_uniform_escape_of_compact_monotone_family (f ∘ Φ) (hf.continuous.comp hΦ.continuous) hMono hK₀
    intro z hz
    obtain ⟨he, hn, hLimit⟩ := hSheet₀ z hz
    obtain ⟨t, _, ht⟩ := (hEscape z he hn).1 hLimit
    exact ⟨t, ht⟩
  · let G (y : M × ℝ) := -f (Φ (y.1, -y.2))
    have hG : Continuous G :=
      (hf.continuous.comp (hΦ.continuous.comp (continuous_fst.prodMk continuous_snd.neg))).neg
    have hGMono (y : M) : Monotone (fun t => G (y, t)) := by
      intro a b hab
      exact neg_le_neg (hMono y (neg_le_neg hab))
    have hEsc (z : M) (hz : z ∈ K₁) : ∃ t, -f p < G (z, t) := by
      obtain ⟨he, hn, hLimit⟩ := hSheet₁ z hz
      obtain ⟨t, _, ht⟩ := (hEscape z he hn).2 hLimit
      refine ⟨-t, ?_⟩
      change -f p < -f (Φ (z, - -t))
      rw [neg_neg]
      exact neg_lt_neg ht
    obtain ⟨t, ht, ε, hε, hUniform⟩ := exists_uniform_escape_of_compact_monotone_family G hG hGMono hK₁ hEsc
    refine ⟨-t, neg_nonpos.mpr ht, ε, hε, ?_⟩
    intro z hz
    have he : -f p + ε ≤ -f (Φ (z, -t)) := hUniform z hz
    linarith

end

end Uniruledness.AbelianCover
