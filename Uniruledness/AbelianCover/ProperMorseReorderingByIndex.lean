import Uniruledness.AbelianCover.ProperMorseReorderingByDimension
import Uniruledness.AbelianCover.MorseGradientAsymptoticAxes

/-! Reverse adjacent critical values in index order,
including the extremal Morse indices. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private abbrev Model (I : Type) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)


omit [Fintype I] [DecidableEq I] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem eq_of_eventually_zero_coordinates
    {Z : Type} [TopologicalSpace Z] [Zero Z]
    (c : OpenPartialHomeomorph M Z) (Φ : M × ℝ → M)
    (hZero : ∀ x, Φ (x, 0) = x) (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    {p x : M} {F : Filter ℝ} [NeBot F]
    (hp : p ∈ c.source) (h₀ : c p = 0) (hFixed : ∀ t, Φ (p, t) = p)
    (hLim : Tendsto (fun t => Φ (x, t)) F (𝓝 p))
    (hAxis : ∀ᶠ t in F, c (Φ (x, t)) = 0) : x = p := by
  have hStay := hLim.eventually (c.open_source.eventually_mem hp)
  obtain ⟨t, ht, hZ⟩ := (hStay.and hAxis).exists
  have he := c.injOn ht hp (hZ.trans h₀.symm)
  have hBack : Φ (Φ (x, t), -t) = x := by rw [← hAdd, add_neg_cancel, hZero]
  rw [he, hFixed] at hBack
  exact hBack.symm

set_option maxHeartbeats 11000000 in
set_option maxRecDepth 1700 in
/-- The order of adjacent critical values can be reversed
if the upper index is at most the lower index. This covers
zero-dimensional descending or ascending eigenspaces. -/
theorem exists_properMorse_reorder_adjacent_critical_values_of_index
    (f : M → ℝ) (hf : ContMDiff (Model I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (Model I) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (Model I) R f p = 0})
    (hNondegenerate : ∀ p, mfderiv (Model I) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det) :
    let Crit := {p : M // mfderiv (Model I) R f p = 0}
    let H (p : Crit) := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p.val) 0
    ∃ hH : ∀ p : Crit, (H p).IsSymm,
      let E (p : Crit) := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H p) (hH p) i}
      ∀ (p q : Crit), f p.val < f q.val →
        (∀ x : Crit, f x.val ∉ Ioo (f p.val) (f q.val)) →
        finrank ℝ (E q) ≤ finrank ℝ (E p) →
          ∃ ε > 0, ∀ a ∈ Ioo (f p.val - ε) (f p.val),
            ∃ g : M → ℝ, ContMDiff (Model I) R ∞ g ∧
              (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧ g p.val = f p.val ∧ g q.val = a ∧
              (∃ K ⊆ f ⁻¹' Ioi (f p.val - ε), IsCompact K ∧ EqOn g f Kᶜ) ∧
              {x | mfderiv (Model I) R g x = 0} = {x | mfderiv (Model I) R f x = 0} ∧
              (∀ x : Crit, x ≠ q → g x.val = f x.val) ∧
              (∀ x : Crit, morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x.val) 0 =
                morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x.val) 0) ∧
              InjOn g {x | mfderiv (Model I) R g x = 0} := by
  dsimp only
  let Crit := {p : M // mfderiv (Model I) R f p = 0}
  let H (p : Crit) := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p.val) 0
  obtain ⟨hH, c, U, W, Φ, K, hK, hOff, hCharts, hW, hΦ, hZero, hFlow, hAdd,
    hNonneg, hWide, _⟩ :=
    exists_properMorse_smooth_connecting_level_spheres f hf hCompact hFinite hNondegenerate
  let E (p : Crit) := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H p) (hH p) i}
  let V (p : Crit) := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) (hH p) i}
  refine ⟨hH, ?_⟩
  intro p q hpq hAdj hIndex
  change finrank ℝ (E q) ≤ finrank ℝ (E p) at hIndex
  have hSum (x : Crit) : finrank ℝ (E x) + finrank ℝ (V x) = Fintype.card I := by
    dsimp [E, V]
    rw [finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_subtype_compl]
    exact Nat.add_sub_of_le (Fintype.card_subtype_le (morseNegativeEigenvalue (H x) (hH x)))
  have hOnly (x : M) (hx : mfderiv (Model I) R f x = 0) (hIn : f x ∈ Icc (f p.val) (f q.val)) :
      x = p.val ∨ x = q.val := by
    rcases hIn.1.eq_or_lt with he | he
    · exact Or.inl (hDistinct hx p.property he.symm)
    rcases hIn.2.eq_or_lt with hq | hq
    · exact Or.inr (hDistinct hx q.property hq)
    exact (hAdj ⟨x, hx⟩ ⟨he, hq⟩).elim
  have hWZero (x : Crit) : W x.val = 0 := by
    obtain ⟨_, hxU, _, h₀, _, _, _, hMatch⟩ := hCharts x
    exact (hMatch _ hxU).trans (morseChartGradientField_eq_zero_at_center (F := I → ℝ) (c x) h₀)
  have hFixed (x : Crit) (t : ℝ) : Φ (x.val, t) = x.val :=
    congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hW.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) (hFlow x.val)
      (isMIntegralCurve_const (hWZero x)) (hZero x.val)) t
  obtain ⟨hUq, hqU, hUSq, h₀q, hcq, hciq, hHeightq, hMatchq⟩ := hCharts q
  obtain ⟨hUp, hpU, hUSp, h₀p, _, hcip, _, hMatchp⟩ := hCharts p
  by_cases hV : finrank ℝ (V p) = 0
  · let : Subsingleton (V p) := Module.finrank_zero_iff.mp hV
    have hNone (x : M) (hx : Tendsto (fun t => Φ (x, t)) atTop (𝓝 q.val))
        (hp : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p.val)) : False := by
      have hAxis := eventually_morseGradientFlow_on_positive_axis (c p) Φ hZero hAdd hUp hUSp
        (fun z a b hStart hDom => morseGradientFlow_eq_quadratic_in_chart_interval (c p) hcip W hW
          Φ hZero hFlow hMatchp z (a := a) (b := b) hStart hDom) hpU h₀p hp
      have hAxis₀ : ∀ᶠ t in atBot, c p (Φ (x, t)) = 0 :=
        hAxis.mono fun _ h => Prod.ext h (Subsingleton.elim _ _)
      have he := eq_of_eventually_zero_coordinates (c p) Φ hZero hAdd (hUSp hpU) h₀p (hFixed p) hp hAxis₀
      have hConst : Tendsto (fun t : ℝ => p.val) atTop (𝓝 q.val) := by
        simpa only [he, hFixed p] using hx
      exact hpq.ne (congrArg f (tendsto_nhds_unique tendsto_const_nhds hConst))
    exact exists_properMorse_reorder_adjacent_critical_values_using_flow f hf hCompact hFinite hDistinct
      W hW Φ hΦ hZero hFlow hAdd hNonneg hpq hOnly (hWide p q) (hWZero p) hNone
      (c q) hcq hciq h₀q hHeightq hUq hqU hUSq hMatchq
  by_cases hE : finrank ℝ (E q) = 0
  · let : Subsingleton (E q) := Module.finrank_zero_iff.mp hE
    have hNone (x : M) (hx : Tendsto (fun t => Φ (x, t)) atTop (𝓝 q.val))
        (hp : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p.val)) : False := by
      have hAxis := eventually_morseGradientFlow_on_negative_axis (c q) Φ hZero hAdd hUq hUSq
        (fun z a b hStart hDom => morseGradientFlow_eq_quadratic_in_chart_interval (c q) hciq W hW
          Φ hZero hFlow hMatchq z (a := a) (b := b) hStart hDom) hqU h₀q hx
      have hAxis₀ : ∀ᶠ t in atTop, c q (Φ (x, t)) = 0 :=
        hAxis.mono fun _ h => Prod.ext (Subsingleton.elim _ _) h
      have he := eq_of_eventually_zero_coordinates (c q) Φ hZero hAdd (hUSq hqU) h₀q (hFixed q) hx hAxis₀
      have hConst : Tendsto (fun _ : ℝ => q.val) atBot (𝓝 p.val) := by
        simpa only [he, hFixed q] using hp
      exact hpq.ne (congrArg f (tendsto_nhds_unique hConst tendsto_const_nhds))
    exact exists_properMorse_reorder_adjacent_critical_values_using_flow f hf hCompact hFinite hDistinct
      W hW Φ hΦ hZero hFlow hAdd hNonneg hpq hOnly (hWide p q) (hWZero p) hNone
      (c q) hcq hciq h₀q hHeightq hUq hqU hUSq hMatchq
  have hTotal := hSum p
  have hCard : finrank ℝ (V p) + finrank ℝ (E q) ≤ Fintype.card I := by omega
  let m := finrank ℝ (V p) - 1
  let n := finrank ℝ (E q) - 1
  let d := Fintype.card I - 1
  have hm : finrank ℝ (V p) = m + 1 := by dsimp [m]; omega
  have hn : finrank ℝ (E q) = n + 1 := by dsimp [n]; omega
  have hd : Fintype.card I = d + 1 := by dsimp [d]; omega
  have hDim : m + n < d := by dsimp [m, n, d]; omega
  obtain ⟨hH', h⟩ := exists_properMorse_reorder_adjacent_critical_values_of_dimension f hf hCompact
    hFinite hDistinct hNondegenerate
  have he : hH' = hH := Subsingleton.elim _ _
  subst hH'
  exact h p q hpq hAdj m n d hm hn hd hDim

end

end Uniruledness.AbelianCover
