import Uniruledness.AbelianCover.CompactGradientOrbitLimits
import Uniruledness.AbelianCover.UniformGradientEscape

/-! A trajectory trapped above a regular height in a
compact Morse band converges to one critical point when
the critical heights are distinct. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 5100000 in
/-- A backward trajectory either exits below the prescribed
height or tends to a critical point of the compact band.
Distinct critical heights give a unique possible limit. -/
theorem gradient_orbit_descends_past_or_converges_to_critical_point
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (Φ : M × ℝ → M) (hΦ : Continuous Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    {x : M} {l : ℝ} (hK : IsCompact (f ⁻¹' Icc l (f x)))
    (hDistinct : InjOn f {y | mfderiv (Model D) R f y = 0})
    (hPos : ∀ y, f y ∈ Icc l (f x) → mfderiv (Model D) R f y ≠ 0 →
      (0 : ℝ) < mfderiv (Model D) R f y (W y)) :
    (∃ t ≤ 0, f (Φ (x, t)) < l) ∨
      ∃ p, f p ∈ Icc l (f x) ∧ mfderiv (Model D) R f p = 0 ∧
        Tendsto (fun t => Φ (x, t)) atBot (𝓝 p) := by
  by_cases hEscape : ∃ t ≤ 0, f (Φ (x, t)) < l
  · exact Or.inl hEscape
  right
  let g (t : ℝ) := f (Φ (x, t))
  have hMono : Monotone g :=
    monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) W Φ hFlow hNonneg x
  have hBound (t : ℝ) (ht : t ≤ 0) : l ≤ g t :=
    le_of_not_gt (fun h => hEscape ⟨t, ht, h⟩)
  have hLim : Tendsto g atBot (𝓝 (⨅ t, g t)) := by
    apply tendsto_atBot_ciInf hMono
    refine ⟨l, ?_⟩
    rintro _ ⟨t, rfl⟩
    by_cases ht : t ≤ 0
    · exact hBound t ht
    · exact (hBound 0 le_rfl).trans (hMono (le_of_not_ge ht))
  have hStay : ∀ᶠ t in atBot, Φ (x, t) ∈ f ⁻¹' Icc l (f x) := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact ⟨hBound t ht, (hMono ht).trans_eq (congrArg f (hZero x))⟩
  have hMap : map (fun t : ℝ => Φ (x, t)) atBot ≤ 𝓟 (f ⁻¹' Icc l (f x)) :=
    le_principal_iff.mpr hStay
  have hCrit (y : M) (hy : y ∈ f ⁻¹' Icc l (f x))
      (hPt : MapClusterPt y atBot (fun t => Φ (x, t))) :
      f y = (⨅ t, g t) ∧ mfderiv (Model D) R f y = 0 := by
    obtain ⟨he, hs⟩ := gradient_orbit_cluster_height_slope_eq_zero f hf W Φ hΦ hZero hFlow hAdd atBot
      (fun s => tendsto_atBot_add_const_right _ s tendsto_id) hLim hPt
    exact ⟨he, by_contra fun h => (hPos y hy h).ne' hs⟩
  obtain ⟨p, hpK, hpC⟩ := hK.exists_mapClusterPt hMap
  obtain ⟨hpHeight, hpCrit⟩ := hCrit p hpK hpC
  refine ⟨p, hpK, hpCrit, hK.tendsto_nhds_of_unique_mapClusterPt hStay fun y hy hyC => ?_⟩
  obtain ⟨hyHeight, hyCrit⟩ := hCrit y hy hyC
  exact hDistinct hyCrit hpCrit (hyHeight.trans hpHeight.symm)

/-- A compact family of points avoiding all the backward
limit sheets in the band crosses below the lower height
in a common finite time with a common positive margin. -/
theorem exists_uniform_backward_escape_of_compact_family_avoiding_critical_sheets
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (Φ : M × ℝ → M) (hΦ : Continuous Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    {l u : ℝ} (hK : ∀ b : ℝ, IsCompact (f ⁻¹' Icc l b))
    (hDistinct : InjOn f {y | mfderiv (Model D) R f y = 0})
    (hPos : ∀ y, f y ∈ Icc l u → mfderiv (Model D) R f y ≠ 0 →
      (0 : ℝ) < mfderiv (Model D) R f y (W y))
    {A : Set M} (hA : IsCompact A) (hIn : A ⊆ f ⁻¹' Iic u)
    (hAvoid : ∀ x ∈ A, ∀ p, f p ∈ Icc l u → mfderiv (Model D) R f p = 0 →
      ¬ Tendsto (fun t => Φ (x, t)) atBot (𝓝 p)) :
    ∃ t ≤ 0, ∃ ε > 0, ∀ x ∈ A, f (Φ (x, t)) ≤ l - ε := by
  let G (z : M × ℝ) := -f (Φ (z.1, -z.2))
  have hG : Continuous G :=
    (hf.continuous.comp (hΦ.comp (continuous_fst.prodMk continuous_snd.neg))).neg
  have hMono (x : M) : Monotone (fun t => G (x, t)) := fun s t h =>
    neg_le_neg (monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) W Φ hFlow hNonneg x
      (neg_le_neg h))
  have hEscape (x : M) (hx : x ∈ A) : ∃ t, -l < G (x, t) := by
    rcases gradient_orbit_descends_past_or_converges_to_critical_point f hf W Φ hΦ hZero hFlow hAdd
      hNonneg (hK (f x)) hDistinct (fun y hy hr => hPos y ⟨hy.1, hy.2.trans (hIn hx)⟩ hr) with
      ⟨t, _, ht⟩ | ⟨p, hp, hCrit, hLim⟩
    · refine ⟨-t, ?_⟩
      simpa only [G, neg_neg] using neg_lt_neg ht
    · exact (hAvoid x hx p ⟨hp.1, hp.2.trans (hIn hx)⟩ hCrit hLim).elim
  obtain ⟨T, hT, ε, hε, hAll⟩ := exists_uniform_escape_of_compact_monotone_family G hG hMono hA hEscape
  refine ⟨-T, neg_nonpos.mpr hT, ε, hε, fun x hx => ?_⟩
  have he := hAll x hx
  change -l + ε ≤ -f (Φ (x, -T)) at he
  linarith

end

end Uniruledness.AbelianCover
