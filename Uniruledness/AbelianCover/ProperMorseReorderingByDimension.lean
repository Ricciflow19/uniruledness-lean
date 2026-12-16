import Uniruledness.AbelianCover.ProperMorseShortenedConnectingBands
import Uniruledness.AbelianCover.MorseCriticalValueReordering
import Uniruledness.AbelianCover.TransverseHitsBeyondUniqueMorseConnection

/-! Adjacent critical points can be reordered when their
connecting sphere dimensions force disjointness after a
perturbation of the gradient field. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private abbrev Model (I : Type) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

omit [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
/-- An orbit whose two endpoint heights straddle a level
crosses that level. -/
theorem exists_orbit_hit_between_limit_heights
    (f : M → ℝ) (hf : Continuous f) (Φ : M × ℝ → M) (hΦ : Continuous Φ)
    {x p q : M} {b : ℝ} (hpb : f p < b) (hbq : b < f q)
    (hp : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p))
    (hq : Tendsto (fun t => Φ (x, t)) atTop (𝓝 q)) :
    ∃ t : ℝ, f (Φ (x, t)) = b := by
  have hLow : ∀ᶠ t in atBot, f (Φ (x, t)) < b :=
    (hf.continuousAt.tendsto.comp hp).eventually (Iio_mem_nhds hpb)
  have hHigh : ∀ᶠ t in atTop, b < f (Φ (x, t)) :=
    (hf.continuousAt.tendsto.comp hq).eventually (Ioi_mem_nhds hbq)
  obtain ⟨s, hs, hsb⟩ := ((eventually_le_atBot (0 : ℝ)).and hLow).exists
  obtain ⟨t, ht, htb⟩ := ((eventually_ge_atTop (0 : ℝ)).and hHigh).exists
  have h : Continuous (fun u => f (Φ (x, u))) :=
    hf.comp (hΦ.comp (continuous_const.prodMk continuous_id))
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc (hs.trans ht) h.continuousOn
    (show b ∈ Icc (f (Φ (x, s))) (f (Φ (x, t))) from ⟨hsb.le, htb.le⟩)
  exact ⟨u, hu⟩

set_option maxHeartbeats 7200000 in
omit [SigmaCompactSpace M] [ConnectedSpace M] in
/-- With no connecting orbit and an isolated adjacent
critical band, lower the upper critical value to or below the other
without changing the other critical values. Both heights stay in
the prescribed window wherever the function is perturbed. -/
theorem exists_properMorse_lower_adjacent_critical_value_in_window_using_flow
    {E V : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (f : M → ℝ) (hf : ContMDiff (Model I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (Model I) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (Model I) R f p = 0})
    (W : ∀ x : M, TangentSpace (Model I) x)
    (hW : ContMDiff (Model I) ((Model I).prod (Model I)) ∞
      (fun x => TotalSpace.mk' (I → ℝ) x (W x)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model I).prod R) (Model I) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model I) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model I) R f y (W y))
    {p q : {p : M // mfderiv (Model I) R f p = 0}} (hpq : f p.val < f q.val)
    (hOnly : ∀ x, mfderiv (Model I) R f x = 0 → f x ∈ Icc (f p.val) (f q.val) →
      x = p.val ∨ x = q.val)
    (hWide : ∃ ε > 0, ∀ x, f x ∈ Icc (f p.val - ε) (f q.val + ε) →
      mfderiv (Model I) R f x ≠ 0 → (0 : ℝ) < mfderiv (Model I) R f x (W x))
    (hWZero : W p.val = 0)
    (hNone : ∀ x : M, Tendsto (fun t => Φ (x, t)) atTop (𝓝 q.val) →
      ¬ Tendsto (fun t => Φ (x, t)) atBot (𝓝 p.val))
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (Model I) 𝓘(ℝ, E × V) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ, E × V) (Model I) ∞ c.symm c.target)
    (h₀ : c q.val = 0) (hHeight : ∀ x ∈ c.source, f x = f q.val + quadraticMorseFunction (c x))
    {U : Set M} (hU : IsOpen U) (hqU : q.val ∈ U) (hUS : U ⊆ c.source)
    (hMatch : ∀ x ∈ U, W x = morseChartGradientField c x) :
    let Crit := {p : M // mfderiv (Model I) R f p = 0}
    ∃ ε > 0,
      (∀ x, mfderiv (Model I) R f x = 0 → f x ∈ Icc (f p.val - ε) (f q.val + ε) →
        x = p.val ∨ x = q.val) ∧
      ∀ a ∈ Ioc (f p.val - ε) (f p.val), ∀ upper > f q.val,
      ∃ g : M → ℝ, ContMDiff (Model I) R ∞ g ∧
        (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧ g p.val = f p.val ∧ g q.val = a ∧
        (∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ ∧
          MapsTo f K (Ioo (f p.val - ε) upper) ∧ MapsTo g K (Ioo (f p.val - ε) upper)) ∧
        {x | mfderiv (Model I) R g x = 0} = {x | mfderiv (Model I) R f x = 0} ∧
        (∀ x : Crit, x ≠ q → g x.val = f x.val) ∧
        (∀ x : Crit, morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x.val) 0 =
          morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x.val) 0) ∧
        (a < f p.val → InjOn g {x | mfderiv (Model I) R g x = 0}) := by
  obtain ⟨ε, hε, hPos⟩ := hWide
  obtain ⟨η, hη, hCritical⟩ := exists_wider_band_with_two_critical_points f hFinite hpq hOnly hε
  have hFixed (t : ℝ) : Φ (p.val, t) = p.val :=
    congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hW.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) (hFlow p.val) (isMIntegralCurve_const hWZero) (hZero p.val)) t
  have hSlope (x : M) (hx : f x ∈ Icc (f p.val - η) (f q.val)) (hp : x ≠ p.val) (hq : x ≠ q.val) :
      (0 : ℝ) < mfderiv (Model I) R f x (W x) :=
    hPos x ⟨(sub_le_sub_left hη.2 _).trans hx.1, hx.2.trans (le_add_of_nonneg_right hε.le)⟩
      (fun h => (hCritical x h ⟨hx.1, hx.2.trans (le_add_of_nonneg_right hη.1.le)⟩).elim hp hq)
  refine ⟨η, hη.1, hCritical, fun a ha upper hUpper => ?_⟩
  obtain ⟨g, hg, hValue, _, hSupp, hCompactG, hCrit, hGerm, _⟩ :=
    exists_lower_morse_critical_value_of_no_connecting_orbit_in_height_window f hf W hW Φ hΦ hZero hFlow hAdd
      hNonneg hCompact ha.1 ha.2 hpq hUpper hFixed hSlope hNone c hc hci h₀ hHeight hU hqU hUS hMatch
  have hOther (x : {p | mfderiv (Model I) R f p = 0}) (hx : x ≠ q) : g x.val = f x.val :=
    ((hGerm x.val x.property).2 (fun h => hx (Subtype.ext h))).eq_of_nhds
  have hpNe : p ≠ q := fun he => hpq.ne (congrArg (fun x => f x.val) he)
  refine ⟨g, hg, hCompactG, hOther p hpNe, hValue, hSupp, hCrit, hOther, ?_, ?_⟩
  · intro x
    obtain ⟨_, h⟩ := (hGerm x.val x.property).1
    exact centeredMorseHessian_eq_of_add_constant_germ h
  · intro haStrict
    rw [hCrit]
    intro x hx y hy hEq
    let x₀ : {p | mfderiv (Model I) R f p = 0} := ⟨x, hx⟩
    let y₀ : {p | mfderiv (Model I) R f p = 0} := ⟨y, hy⟩
    change g x₀.val = g y₀.val at hEq
    have hNoValue (z : {p | mfderiv (Model I) R f p = 0}) (hz : z ≠ q) : g z.val ≠ a := by
      intro he
      have hF : f z.val = a := (hOther z hz).symm.trans he
      have hBand : f z.val ∈ Icc (f p.val - η) (f q.val + η) :=
        hF.symm ▸ ⟨ha.1.le, (ha.2.trans hpq.le).trans (le_add_of_nonneg_right hη.1.le)⟩
      rcases hCritical z.val z.property hBand with hP | hQ
      · exact haStrict.ne (hF.symm.trans (congrArg f hP))
      · exact hz (Subtype.ext hQ)
    by_cases hxq : x₀ = q
    · by_cases hyq : y₀ = q
      · exact congrArg Subtype.val (hxq.trans hyq.symm)
      · exact (hNoValue y₀ hyq (hEq.symm.trans ((congrArg (fun z => g z.val) hxq).trans hValue))).elim
    · by_cases hyq : y₀ = q
      · exact (hNoValue x₀ hxq (hEq.trans ((congrArg (fun z => g z.val) hyq).trans hValue))).elim
      · exact hDistinct hx hy ((hOther x₀ hxq).symm.trans (hEq.trans (hOther y₀ hyq)))

omit [SigmaCompactSpace M] [ConnectedSpace M] in
set_option maxHeartbeats 7200000 in
omit [SigmaCompactSpace M] [ConnectedSpace M] in
/-- With no connecting orbit and an isolated adjacent
critical band, lower the upper critical value to or below the other
without changing the other critical values. -/
theorem exists_properMorse_lower_adjacent_critical_value_using_flow
    {E V : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (f : M → ℝ) (hf : ContMDiff (Model I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (Model I) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (Model I) R f p = 0})
    (W : ∀ x : M, TangentSpace (Model I) x)
    (hW : ContMDiff (Model I) ((Model I).prod (Model I)) ∞
      (fun x => TotalSpace.mk' (I → ℝ) x (W x)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model I).prod R) (Model I) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model I) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model I) R f y (W y))
    {p q : {p : M // mfderiv (Model I) R f p = 0}} (hpq : f p.val < f q.val)
    (hOnly : ∀ x, mfderiv (Model I) R f x = 0 → f x ∈ Icc (f p.val) (f q.val) →
      x = p.val ∨ x = q.val)
    (hWide : ∃ ε > 0, ∀ x, f x ∈ Icc (f p.val - ε) (f q.val + ε) →
      mfderiv (Model I) R f x ≠ 0 → (0 : ℝ) < mfderiv (Model I) R f x (W x))
    (hWZero : W p.val = 0)
    (hNone : ∀ x : M, Tendsto (fun t => Φ (x, t)) atTop (𝓝 q.val) →
      ¬ Tendsto (fun t => Φ (x, t)) atBot (𝓝 p.val))
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (Model I) 𝓘(ℝ, E × V) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ, E × V) (Model I) ∞ c.symm c.target)
    (h₀ : c q.val = 0) (hHeight : ∀ x ∈ c.source, f x = f q.val + quadraticMorseFunction (c x))
    {U : Set M} (hU : IsOpen U) (hqU : q.val ∈ U) (hUS : U ⊆ c.source)
    (hMatch : ∀ x ∈ U, W x = morseChartGradientField c x) :
    let Crit := {p : M // mfderiv (Model I) R f p = 0}
    ∃ ε > 0, ∀ a ∈ Ioc (f p.val - ε) (f p.val),
      ∃ g : M → ℝ, ContMDiff (Model I) R ∞ g ∧
        (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧ g p.val = f p.val ∧ g q.val = a ∧
        (∃ K ⊆ f ⁻¹' Ioi (f p.val - ε), IsCompact K ∧ EqOn g f Kᶜ) ∧
        {x | mfderiv (Model I) R g x = 0} = {x | mfderiv (Model I) R f x = 0} ∧
        (∀ x : Crit, x ≠ q → g x.val = f x.val) ∧
        (∀ x : Crit, morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x.val) 0 =
          morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x.val) 0) ∧
        (a < f p.val → InjOn g {x | mfderiv (Model I) R g x = 0}) := by
  obtain ⟨ε, hε, _, hLower⟩ := exists_properMorse_lower_adjacent_critical_value_in_window_using_flow
    f hf hCompact hFinite hDistinct W hW Φ hΦ hZero hFlow hAdd hNonneg hpq hOnly hWide hWZero hNone
    c hc hci h₀ hHeight hU hqU hUS hMatch
  refine ⟨ε, hε, fun a ha => ?_⟩
  obtain ⟨g, hg, hC, hP, hQ, ⟨K, hK, hEq, hWin, _⟩, hCrit, hOther, hHess, hInj⟩ :=
    hLower a ha (f q.val + 1) (lt_add_of_pos_right _ zero_lt_one)
  exact ⟨g, hg, hC, hP, hQ, ⟨K, fun y hy => (hWin hy).1, hK, hEq⟩, hCrit, hOther, hHess, hInj⟩

/-- Lower the upper critical value strictly past the adjacent lower
one when there is no connecting orbit. -/
theorem exists_properMorse_reorder_adjacent_critical_values_using_flow
    {E V : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (f : M → ℝ) (hf : ContMDiff (Model I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (Model I) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (Model I) R f p = 0})
    (W : ∀ x : M, TangentSpace (Model I) x)
    (hW : ContMDiff (Model I) ((Model I).prod (Model I)) ∞
      (fun x => TotalSpace.mk' (I → ℝ) x (W x)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model I).prod R) (Model I) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model I) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model I) R f y (W y))
    {p q : {p : M // mfderiv (Model I) R f p = 0}} (hpq : f p.val < f q.val)
    (hOnly : ∀ x, mfderiv (Model I) R f x = 0 → f x ∈ Icc (f p.val) (f q.val) →
      x = p.val ∨ x = q.val)
    (hWide : ∃ ε > 0, ∀ x, f x ∈ Icc (f p.val - ε) (f q.val + ε) →
      mfderiv (Model I) R f x ≠ 0 → (0 : ℝ) < mfderiv (Model I) R f x (W x))
    (hWZero : W p.val = 0)
    (hNone : ∀ x : M, Tendsto (fun t => Φ (x, t)) atTop (𝓝 q.val) →
      ¬ Tendsto (fun t => Φ (x, t)) atBot (𝓝 p.val))
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (Model I) 𝓘(ℝ, E × V) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ, E × V) (Model I) ∞ c.symm c.target)
    (h₀ : c q.val = 0) (hHeight : ∀ x ∈ c.source, f x = f q.val + quadraticMorseFunction (c x))
    {U : Set M} (hU : IsOpen U) (hqU : q.val ∈ U) (hUS : U ⊆ c.source)
    (hMatch : ∀ x ∈ U, W x = morseChartGradientField c x) :
    let Crit := {p : M // mfderiv (Model I) R f p = 0}
    ∃ ε > 0, ∀ a ∈ Ioo (f p.val - ε) (f p.val),
      ∃ g : M → ℝ, ContMDiff (Model I) R ∞ g ∧
        (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧ g p.val = f p.val ∧ g q.val = a ∧
        (∃ K ⊆ f ⁻¹' Ioi (f p.val - ε), IsCompact K ∧ EqOn g f Kᶜ) ∧
        {x | mfderiv (Model I) R g x = 0} = {x | mfderiv (Model I) R f x = 0} ∧
        (∀ x : Crit, x ≠ q → g x.val = f x.val) ∧
        (∀ x : Crit, morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x.val) 0 =
          morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x.val) 0) ∧
        InjOn g {x | mfderiv (Model I) R g x = 0} := by
  obtain ⟨ε, hε, hLower⟩ := exists_properMorse_lower_adjacent_critical_value_using_flow
    f hf hCompact hFinite hDistinct W hW Φ hΦ hZero hFlow hAdd hNonneg hpq hOnly hWide
    hWZero hNone c hc hci h₀ hHeight hU hqU hUS hMatch
  refine ⟨ε, hε, fun a ha => ?_⟩
  obtain ⟨g, hg, hC, hP, hQ, hSupp, hCrit, hOther, hHess, hInj⟩ := hLower a ⟨ha.1, ha.2.le⟩
  exact ⟨g, hg, hC, hP, hQ, hSupp, hCrit, hOther, hHess, hInj ha.2⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 1600 in
/-- If the two connecting sphere dimensions sum to less
than the regular level dimension, adjacent critical
values can be coalesced or swapped. The remaining
critical values and every critical Hessian are preserved. The two
functions agree outside the chosen height window. -/
theorem exists_properMorse_lower_adjacent_critical_value_in_window_of_dimension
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
      let V (p : Crit) := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) (hH p) i}
      ∀ (p q : Crit), f p.val < f q.val →
        (∀ x : Crit, f x.val ∉ Ioo (f p.val) (f q.val)) →
        ∀ (m n d : ℕ), finrank ℝ (V p) = m + 1 → finrank ℝ (E q) = n + 1 →
          Fintype.card I = d + 1 → m + n < d →
          ∃ ε > 0,
            (∀ x, mfderiv (Model I) R f x = 0 → f x ∈ Icc (f p.val - ε) (f q.val + ε) →
              x = p.val ∨ x = q.val) ∧
            ∀ a ∈ Ioc (f p.val - ε) (f p.val), ∀ upper > f q.val,
            ∃ g : M → ℝ, ContMDiff (Model I) R ∞ g ∧
              (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧ g p.val = f p.val ∧ g q.val = a ∧
              (∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ ∧
                MapsTo f K (Ioo (f p.val - ε) upper) ∧ MapsTo g K (Ioo (f p.val - ε) upper)) ∧
              {x | mfderiv (Model I) R g x = 0} = {x | mfderiv (Model I) R f x = 0} ∧
              (∀ x : Crit, x ≠ q → g x.val = f x.val) ∧
              (∀ x : Crit, morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x.val) 0 =
                morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x.val) 0) ∧
              (a < f p.val → InjOn g {x | mfderiv (Model I) R g x = 0}) := by
  dsimp only
  obtain ⟨hH, c, hPairs⟩ := exists_properMorse_transverse_connecting_orbits_of_finrank_le
    f hf hCompact hFinite hNondegenerate
  refine ⟨hH, ?_⟩
  intro p q hpq hAdjacent m n d hm hn hd hDim
  let b := (f p.val + f q.val) / 2
  have hpb : f p.val < b := by dsimp [b]; linarith
  have hbq : b < f q.val := by dsimp [b]; linarith
  obtain ⟨B, W, Φ, e, j, hW, hΦ, hZero, hFlow, hAdd, hNonneg, _, hWide, hTrans,
    _, hCharts, _, _, _, _, _, _, hRange⟩ :=
    hPairs p q b hpb hbq hAdjacent m n d hm hn hd hDim.le
  let V := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue
    (morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p.val) 0) (hH p) i}
  let E := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue
    (morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f q.val) 0) (hH q) i}
  let : Fact (finrank ℝ V = m + 1) := ⟨hm⟩
  let : Fact (finrank ℝ E = n + 1) := ⟨hn⟩
  let := B.chartedSpace
  let := B.isManifold
  have hNone (x : M) (hx : Tendsto (fun t => Φ (x, t)) atTop (𝓝 q.val))
      (hxp : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p.val)) : False := by
    obtain ⟨t, ht⟩ := exists_orbit_hit_between_limit_heights f hf.continuous Φ hΦ.continuous hpb hbq hxp hx
    let z : {x : M // f x = b} := ⟨Φ (x, t), ht⟩
    have hz : z ∈ range e ∩ range j := hRange.symm ▸
      (show z ∈ {y : {x : M // f x = b} |
        Tendsto (fun s => Φ (y.val, s)) atBot (𝓝 p.val) ∧
        Tendsto (fun s => Φ (y.val, s)) atTop (𝓝 q.val)} from
        ⟨tendsto_atBot_orbit_of_time_shift Φ hAdd hxp t, tendsto_atTop_orbit_of_time_shift Φ hAdd hx t⟩)
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hz
    have hDimension := (hTrans u v (hu.trans hv.symm)).finrank_le
    rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hDimension
    exact hDim.not_ge hDimension
  have hOnly (x : M) (hx : mfderiv (Model I) R f x = 0) (hIn : f x ∈ Icc (f p.val) (f q.val)) :
      x = p.val ∨ x = q.val := by
    rcases hIn.1.eq_or_lt with he | he
    · exact Or.inl (hDistinct hx p.property he.symm)
    rcases hIn.2.eq_or_lt with hq | hq
    · exact Or.inr (hDistinct hx q.property hq)
    exact (hAdjacent ⟨x, hx⟩ ⟨he, hq⟩).elim
  obtain ⟨Up, _, hpU, _, hp₀, _, _, _, hpMatch⟩ := hCharts p
  have hWZero : W p.val = 0 :=
    (hpMatch _ hpU).trans (morseChartGradientField_eq_zero_at_center (F := I → ℝ) (c p) hp₀)
  obtain ⟨U, hU, hqU, hUS, h₀, hc, hci, hHeight, hMatch⟩ := hCharts q
  exact exists_properMorse_lower_adjacent_critical_value_in_window_using_flow f hf hCompact hFinite hDistinct
    W hW Φ hΦ hZero hFlow hAdd hNonneg hpq hOnly hWide hWZero hNone
    (c q) hc hci h₀ hHeight hU hqU hUS hMatch

set_option maxRecDepth 1600 in
/-- If the two connecting sphere dimensions sum to less
than the regular level dimension, adjacent critical
values can be coalesced or swapped. The remaining
critical values and every critical Hessian are preserved. -/
theorem exists_properMorse_lower_adjacent_critical_value_of_dimension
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
      let V (p : Crit) := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) (hH p) i}
      ∀ (p q : Crit), f p.val < f q.val →
        (∀ x : Crit, f x.val ∉ Ioo (f p.val) (f q.val)) →
        ∀ (m n d : ℕ), finrank ℝ (V p) = m + 1 → finrank ℝ (E q) = n + 1 →
          Fintype.card I = d + 1 → m + n < d →
          ∃ ε > 0, ∀ a ∈ Ioc (f p.val - ε) (f p.val),
            ∃ g : M → ℝ, ContMDiff (Model I) R ∞ g ∧
              (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧ g p.val = f p.val ∧ g q.val = a ∧
              (∃ K ⊆ f ⁻¹' Ioi (f p.val - ε), IsCompact K ∧ EqOn g f Kᶜ) ∧
              {x | mfderiv (Model I) R g x = 0} = {x | mfderiv (Model I) R f x = 0} ∧
              (∀ x : Crit, x ≠ q → g x.val = f x.val) ∧
              (∀ x : Crit, morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x.val) 0 =
                morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x.val) 0) ∧
              (a < f p.val → InjOn g {x | mfderiv (Model I) R g x = 0}) := by
  obtain ⟨hH, hLower⟩ := exists_properMorse_lower_adjacent_critical_value_in_window_of_dimension
    f hf hCompact hFinite hDistinct hNondegenerate
  refine ⟨hH, fun p q hpq hAdjacent m n d hm hn hd hDim => ?_⟩
  obtain ⟨ε, hε, _, hResult⟩ := hLower p q hpq hAdjacent m n d hm hn hd hDim
  refine ⟨ε, hε, fun a ha => ?_⟩
  obtain ⟨g, hg, hC, hP, hQ, ⟨K, hK, hEq, hWin, _⟩, hCrit, hOther, hHess, hInj⟩ :=
    hResult a ha (f q.val + 1) (lt_add_of_pos_right _ zero_lt_one)
  exact ⟨g, hg, hC, hP, hQ, ⟨K, fun y hy => (hWin hy).1, hK, hEq⟩, hCrit, hOther, hHess, hInj⟩

/-- Adjacent critical values can be swapped when the two
connecting sphere dimensions sum to less than the level dimension. -/
theorem exists_properMorse_reorder_adjacent_critical_values_of_dimension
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
      let V (p : Crit) := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) (hH p) i}
      ∀ (p q : Crit), f p.val < f q.val →
        (∀ x : Crit, f x.val ∉ Ioo (f p.val) (f q.val)) →
        ∀ (m n d : ℕ), finrank ℝ (V p) = m + 1 → finrank ℝ (E q) = n + 1 →
          Fintype.card I = d + 1 → m + n < d →
          ∃ ε > 0, ∀ a ∈ Ioo (f p.val - ε) (f p.val),
            ∃ g : M → ℝ, ContMDiff (Model I) R ∞ g ∧
              (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧ g p.val = f p.val ∧ g q.val = a ∧
              (∃ K ⊆ f ⁻¹' Ioi (f p.val - ε), IsCompact K ∧ EqOn g f Kᶜ) ∧
              {x | mfderiv (Model I) R g x = 0} = {x | mfderiv (Model I) R f x = 0} ∧
              (∀ x : Crit, x ≠ q → g x.val = f x.val) ∧
              (∀ x : Crit, morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x.val) 0 =
                morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x.val) 0) ∧
              InjOn g {x | mfderiv (Model I) R g x = 0} := by
  obtain ⟨hH, hLower⟩ := exists_properMorse_lower_adjacent_critical_value_of_dimension
    f hf hCompact hFinite hDistinct hNondegenerate
  refine ⟨hH, fun p q hpq hAdjacent m n d hm hn hd hDim => ?_⟩
  obtain ⟨ε, hε, hResult⟩ := hLower p q hpq hAdjacent m n d hm hn hd hDim
  refine ⟨ε, hε, fun a ha => ?_⟩
  obtain ⟨g, hg, hC, hP, hQ, hSupp, hCrit, hOther, hHess, hInj⟩ := hResult a ⟨ha.1, ha.2.le⟩
  exact ⟨g, hg, hC, hP, hQ, hSupp, hCrit, hOther, hHess, hInj ha.2⟩

end

end Uniruledness.AbelianCover
