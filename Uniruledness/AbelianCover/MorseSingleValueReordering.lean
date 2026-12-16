import Uniruledness.AbelianCover.MorseCriticalValueReordering
import Uniruledness.AbelianCover.AdjacentMorseCriticalValueBand
import Mathlib.Data.Finset.Max

/-! Move a chosen Morse critical value down until it is
adjacent to a lower critical value, preserving the flow
and keeping the changes within a specified height band. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D M E V : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev J (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev R := J ℝ

omit [TopologicalSpace M] [T2Space M] in
/-- The band below and the band above a compactly
supported height change have unchanged end levels. -/
theorem height_bands_eq_of_eq_off_support_in_open_height_window
    (f g : M → ℝ) {a b : ℝ} {K : Set M} (hEq : EqOn g f Kᶜ)
    (hf : MapsTo f K (Ioo a b)) (hg : MapsTo g K (Ioo a b)) :
    g ⁻¹' Ioo a b = f ⁻¹' Ioo a b ∧ g ⁻¹' Icc a b = f ⁻¹' Icc a b := by
  classical
  constructor
  · ext x
    change g x ∈ Ioo a b ↔ f x ∈ Ioo a b
    by_cases hx : x ∈ K
    · exact iff_of_true (hg hx) (hf hx)
    · rw [hEq hx]
  · ext x
    change g x ∈ Icc a b ↔ f x ∈ Icc a b
    by_cases hx : x ∈ K
    · exact iff_of_true (Ioo_subset_Icc_self (hg hx)) (Ioo_subset_Icc_self (hf hx))
    · rw [hEq hx]

/-- A height change that moves just one critical value,
preserves every critical germ up to a constant, and
retains the gradient direction. -/
structure SingleMorseHeightAdjustment
    (f : M → ℝ) (W : ∀ y : M, TangentSpace (J D) y)
    (q : M) (a b : ℝ) (g : M → ℝ) : Prop where
  smooth : ContMDiff (J D) R ∞ g
  compact_bands : ∀ l u, IsCompact (g ⁻¹' Icc l u)
  same_critical_set : {x | mfderiv (J D) R g x = 0} = {x | mfderiv (J D) R f x = 0}
  distinct : InjOn g {x | mfderiv (J D) R f x = 0}
  other_values : ∀ x, mfderiv (J D) R f x = 0 → x ≠ q → g x = f x
  germs : ∀ x, mfderiv (J D) R f x = 0 → ∃ s : ℝ, g =ᶠ[𝓝 x] fun y => f y + s
  scale : ∀ x, ∃ s : ℝ, 0 < s ∧
    let dg : ℝ := mfderiv (J D) R g x (W x)
    let df : ℝ := mfderiv (J D) R f x (W x)
    dg = s * df
  support : ∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo a b) ∧ MapsTo g K (Ioo a b)

omit [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ, D) ∞ M] in
omit [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ, D) ∞ M] in
/-- A critical height change with interior support keeps
both the open and closed height bands. -/
theorem SingleMorseHeightAdjustment.bands_eq
    {f g : M → ℝ} {W : ∀ y : M, TangentSpace (J D) y} {q : M} {a b : ℝ}
    (h : SingleMorseHeightAdjustment f W q a b g) :
    g ⁻¹' Ioo a b = f ⁻¹' Ioo a b ∧ g ⁻¹' Icc a b = f ⁻¹' Icc a b := by
  obtain ⟨K, _, hEq, hf, hg⟩ := h.support
  exact height_bands_eq_of_eq_off_support_in_open_height_window f g hEq hf hg

set_option maxHeartbeats 17000000 in
set_option maxRecDepth 1800 in
/-- Lower the upper point past all intervening critical
values without moving any of those points. It suffices
that none of their trajectories connect to the upper
point. The height direction and both bands are preserved. -/
theorem exists_lower_morse_value_adjacent_to_chosen_lower_point
    (f : M → ℝ) (hf : ContMDiff (J D) R ∞ f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {x | mfderiv (J D) R f x = 0}.Finite)
    (hDistinct : InjOn f {x | mfderiv (J D) R f x = 0})
    (W : ∀ y : M, TangentSpace (J D) y)
    (hW : ContMDiff (J D) ((J D).prod (J D)) ∞ (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((J D).prod R) (J D) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x) (hFlow : ∀ x, IsMIntegralCurve (I := J D) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (J D) R f x (W x))
    {a b : ℝ} (hPos : ∀ x, f x ∈ Icc a b → mfderiv (J D) R f x ≠ 0 →
      (0 : ℝ) < mfderiv (J D) R f x (W x))
    {p q : M} (hp : mfderiv (J D) R f p = 0) (hq : mfderiv (J D) R f q = 0)
    (hap : a < f p) (hpq : f p < f q) (hqb : f q < b)
    (hFixed : ∀ x, mfderiv (J D) R f x = 0 → ∀ t, Φ (x, t) = x)
    (hNo : ∀ x, mfderiv (J D) R f x = 0 → f x ∈ Ioo (f p) (f q) →
      ∀ y, Tendsto (fun t => Φ (y, t)) atTop (𝓝 q) →
        ¬ Tendsto (fun t => Φ (y, t)) atBot (𝓝 x))
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (J D) (J (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (J (E × V)) (J D) ∞ c.symm c.target)
    (h₀ : c q = 0)
    (hHeight : ∀ x ∈ c.source, f x = f q + quadraticMorseFunction (c x))
    {U : Set M} (hU : IsOpen U) (hqU : q ∈ U) (hUS : U ⊆ c.source)
    (hMatch : ∀ x ∈ U, W x = morseChartGradientField c x) :
    ∃ g : M → ℝ, SingleMorseHeightAdjustment f W q a b g ∧
      f p < g q ∧ g q ≤ f q ∧
      ∀ x, mfderiv (J D) R g x = 0 → g x ∈ Icc (g p) (g q) → x = p ∨ x = q := by
  classical
  let Crit := {x : M // mfderiv (J D) R f x = 0}
  let := hFinite.fintype
  let interval (g : M → ℝ) := (Finset.univ : Finset Crit).filter (fun x => g x.val ∈ Ioo (f p) (g q))
  let good (g : M → ℝ) := SingleMorseHeightAdjustment f W q a b g ∧ f p < g q ∧ g q ≤ f q
  have hpNe : p ≠ q := fun h => hpq.ne (congrArg f h)
  have hAdjust (g : M → ℝ) (hg : good g) (hI : (interval g).Nonempty) :
      ∃ j : M → ℝ, good j ∧ (interval j).card < (interval g).card := by
    let C := {x | mfderiv (J D) R g x = 0}
    have hC : C.Finite := by
      change {x | mfderiv (J D) R g x = 0}.Finite
      rw [hg.1.same_critical_set]
      exact hFinite
    have hInG (x : M) (hx : mfderiv (J D) R f x = 0) : x ∈ C := by
      change x ∈ {y | mfderiv (J D) R g y = 0}
      rw [hg.1.same_critical_set]
      exact hx
    have hInF (x : M) (hx : x ∈ C) : mfderiv (J D) R f x = 0 := by
      change x ∈ {y | mfderiv (J D) R f y = 0}
      rw [← hg.1.same_critical_set]
      exact hx
    let maxVal := ((interval g).image (fun x => g x.val)).max' (hI.image _)
    have hMax := ((interval g).image (fun x => g x.val)).isGreatest_max' (hI.image _)
    have hMaxMem : maxVal ∈ (interval g).image (fun x => g x.val) := hMax.1
    obtain ⟨z, hz, hez⟩ := Finset.mem_image.mp hMaxMem
    have hzI : g z.val ∈ Ioo (f p) (g q) := (Finset.mem_filter.mp hz).2
    have hzNe : z.val ≠ q := fun h => hzI.2.ne (congrArg g h)
    have hzF : g z.val = f z.val := hg.1.other_values _ z.property hzNe
    have hOnly (x : M) (hx : x ∈ C) (h : g x ∈ Icc (g z.val) (g q)) : x = z.val ∨ x = q := by
      rcases h.1.eq_or_lt with he | hl
      · exact Or.inl (hg.1.distinct (hInF x hx) z.property he.symm)
      rcases h.2.eq_or_lt with he | hu
      · exact Or.inr (hg.1.distinct (hInF x hx) hq he)
      let v : Crit := ⟨x, hInF x hx⟩
      have hv : v ∈ interval g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzI.1.trans hl, hu⟩
      exact (hl.not_ge ((hMax.2 (Finset.mem_image_of_mem _ hv)).trans_eq hez.symm)).elim
    let η₀ := (g z.val - f p) / 2
    have hη₀ : 0 < η₀ := half_pos (sub_pos.mpr hzI.1)
    obtain ⟨η, hη, hWide⟩ := exists_wider_band_with_two_critical_points g hC hzI.2 hOnly hη₀
    let floor := g z.val - η
    let t := g z.val - η / 2
    have hFloor : f p < floor := by
      have hη' : η ≤ (g z.val - f p) / 2 := hη.2
      dsimp [floor]
      linarith [hzI.1]
    have hft : floor < t := by dsimp [floor, t]; linarith [hη.1]
    have htz : t < g z.val := by dsimp [t]; linarith [hη.1]
    have hWindow (x : M) (hx : g x ∈ Icc floor (g q)) (hZ : x ≠ z.val) (hQ : x ≠ q) :
        (0 : ℝ) < mfderiv (J D) R g x (W x) := by
      have hxG : x ∈ g ⁻¹' Ioo a b :=
        ⟨(hap.trans hFloor).trans_le hx.1, hx.2.trans_lt (hg.2.2.trans_lt hqb)⟩
      have hxF : x ∈ f ⁻¹' Ioo a b := hg.1.bands_eq.1 ▸ hxG
      have hReg : mfderiv (J D) R f x ≠ 0 := by
        intro hC'
        have hCX : x ∈ C := hInG x hC'
        rcases hWide x hCX ⟨hx.1, hx.2.trans (le_add_of_nonneg_right hη.1.le)⟩ with h | h
        · exact hZ h
        · exact hQ h
      obtain ⟨s, hs, he⟩ := hg.1.scale x
      rw [he]
      exact mul_pos hs (hPos x (Ioo_subset_Icc_self hxF) hReg)
    obtain ⟨s, hs⟩ := hg.1.germs q hq
    obtain ⟨O, hOEq, hO, hqO⟩ := mem_nhds_iff.mp hs
    let c' := c.restrOpen O hO
    have hc' : ContMDiffOn (J D) (J (E × V)) ∞ c' c'.source := hc.mono inter_subset_left
    have hci' : ContMDiffOn (J (E × V)) (J D) ∞ c'.symm c'.target :=
      hci.mono inter_subset_left
    have hHeight' (x : M) (hx : x ∈ c'.source) :
        g x = g q + quadraticMorseFunction (c' x) := by
      have hqx : g q = f q + s := hOEq hqO
      rw [hOEq hx.2, hqx]
      change f x + s = f q + s + quadraticMorseFunction (c x)
      rw [hHeight x hx.1]
      ring
    have hNo' := hNo z.val z.property
      ⟨hzF ▸ hzI.1, hzF ▸ hzI.2.trans_le hg.2.2⟩
    have hNonnegG (x : M) : (0 : ℝ) ≤ mfderiv (J D) R g x (W x) := by
      obtain ⟨s, hs, he⟩ := hg.1.scale x
      rw [he]
      exact mul_nonneg hs.le (hNonneg x)
    obtain ⟨j, hj, hjq, _, ⟨L, hL, hEq, hLg, hLj⟩, hCompactJ, hCritJ, hGermJ, hScaleJ⟩ :=
      exists_reorder_morse_critical_values_of_no_connecting_orbit_in_height_window g hg.1.smooth W hW
        Φ hΦ hZero hFlow hAdd hNonnegG hg.1.compact_bands hft htz hzI.2 (hg.2.2.trans_lt hqb)
        (hFixed z.val z.property) hWindow hNo' c' hc' hci' h₀ hHeight'
        (hU.inter hO) ⟨hqU, hqO⟩ (fun x hx => ⟨hUS hx.1, hx.2⟩) (fun x hx => hMatch x hx.1)
    have hCrit : {x | mfderiv (J D) R j x = 0} = {x | mfderiv (J D) R f x = 0} :=
      hCritJ.trans hg.1.same_critical_set
    have hOther (x : M) (hx : mfderiv (J D) R f x = 0) (hNe : x ≠ q) : j x = g x :=
      ((hGermJ x (hInG x hx)).2 hNe).eq_of_nhds
    have hNotAt (x : M) (hx : mfderiv (J D) R f x = 0) (hNe : x ≠ q) : j x ≠ j q := by
      intro h
      rw [hOther x hx hNe, hjq] at h
      rcases hWide x (hInG x hx)
          ⟨h.symm ▸ hft.le, h.trans_le (htz.le.trans (hzI.2.le.trans (le_add_of_nonneg_right hη.1.le)))⟩ with he | he
      · exact htz.ne (he ▸ h.symm)
      · exact hNe he
    have hInj : InjOn j {x | mfderiv (J D) R f x = 0} := by
      intro x hx y hy he
      by_cases hxq : x = q
      · subst x
        by_contra! hyq
        exact hNotAt y hy (Ne.symm hyq) he.symm
      · by_cases hyq : y = q
        · subst y
          exact (hNotAt x hx hxq he).elim
        · exact hg.1.distinct hx hy ((hOther x hx hxq).symm.trans (he.trans (hOther y hy hyq)))
    have hSupport : ∃ K, IsCompact K ∧ EqOn j f Kᶜ ∧ MapsTo f K (Ioo a b) ∧ MapsTo j K (Ioo a b) := by
      obtain ⟨K, hK, hOldEq, hFk, hGk⟩ := hg.1.support
      have hLg' : MapsTo g L (Ioo a b) := fun x hx =>
        ⟨(hap.trans hFloor).trans (hLg hx).1, (hLg hx).2⟩
      refine ⟨K ∪ L, hK.union hL, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · exact (hEq (fun h => hx (Or.inr h))).trans (hOldEq (fun h => hx (Or.inl h)))
      · rcases hx with h | h
        · exact hFk h
        · change x ∈ f ⁻¹' Ioo a b
          rw [← hg.1.bands_eq.1]
          exact hLg' h
      · by_cases hxL : x ∈ L
        · exact ⟨(hap.trans hFloor).trans (hLj hxL).1, (hLj hxL).2⟩
        · exact (hEq hxL).symm ▸ hGk (hx.resolve_right hxL)
    have hGood : good j := by
      refine ⟨⟨hj, hCompactJ, hCrit, hInj, fun x hx hNe => (hOther x hx hNe).trans
        (hg.1.other_values x hx hNe), ?_, ?_, hSupport⟩,
        hjq.symm ▸ hFloor.trans hft, hjq.trans_le (htz.le.trans (hzI.2.le.trans hg.2.2))⟩
      · intro x hx
        obtain ⟨a, ha⟩ := hg.1.germs x hx
        obtain ⟨b, hb⟩ := (hGermJ x (hInG x hx)).1
        exact ⟨a + b, by filter_upwards [ha, hb] with y hy hz; rw [hz, hy]; ring⟩
      · intro x
        obtain ⟨a, ha, he⟩ := hg.1.scale x
        obtain ⟨b, hb, hJ⟩ := hScaleJ x
        refine ⟨b * a, mul_pos hb ha, ?_⟩
        rw [hJ, he]
        let df : ℝ := mfderiv (J D) R f x (W x)
        change b * (a * df) = b * a * df
        exact (mul_assoc b a df).symm
    refine ⟨j, hGood, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)⟩
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      have hxq : x.val ≠ q := fun h => hx'.2.ne (congrArg j h)
      rw [hOther _ x.property hxq, hjq] at hx'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.1, hx'.2.trans (htz.trans hzI.2)⟩
    · intro he
      have hzJ := (Finset.mem_filter.mp (he.symm ▸ hz)).2
      rw [hOther _ z.property hzNe, hjq] at hzJ
      exact htz.not_ge hzJ.2.le
  have hStart : good f := by
    refine ⟨⟨hf, hCompact, rfl, hDistinct, fun _ _ _ => rfl, ?_, ?_, ?_⟩, hpq, le_rfl⟩
    · exact fun _ _ => ⟨0, Filter.Eventually.of_forall (fun _ => (add_zero _).symm)⟩
    · exact fun x => ⟨1, one_pos, (one_mul _).symm⟩
    · exact ⟨∅, isCompact_empty, fun _ _ => rfl, mapsTo_empty _ _, mapsTo_empty _ _⟩
  have hFinish (n : ℕ) : ∀ g, good g → (interval g).card = n →
      ∃ j, good j ∧ interval j = ∅ := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro g hg he
      by_cases ht : (interval g).Nonempty
      · obtain ⟨j, hj, hlt⟩ := hAdjust g hg ht
        exact ih (interval j).card (hlt.trans_eq he) j hj rfl
      · exact ⟨g, hg, Finset.not_nonempty_iff_eq_empty.mp ht⟩
  obtain ⟨g, hg, hEmpty⟩ := hFinish (interval f).card f hStart rfl
  refine ⟨g, hg.1, hg.2.1, hg.2.2, fun x hx h => ?_⟩
  have hpG := hg.1.other_values p hp hpNe
  rcases h.1.eq_or_lt with he | hl
  · exact Or.inl (hg.1.distinct (hg.1.same_critical_set ▸ hx) hp he.symm)
  rcases h.2.eq_or_lt with he | hu
  · exact Or.inr (hg.1.distinct (hg.1.same_critical_set ▸ hx) hq he)
  · have hx' : x ∈ {y | mfderiv (J D) R g y = 0} := hx
    have hxF : mfderiv (J D) R f x = 0 := by
      change x ∈ {y | mfderiv (J D) R f y = 0}
      rw [← hg.1.same_critical_set]
      exact hx'
    let x' : Crit := ⟨x, hxF⟩
    have hMem : x' ∈ interval g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpG.symm.trans_lt hl, hu⟩
    exact (Finset.notMem_empty x' (hEmpty ▸ hMem)).elim

omit [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M] in
/-- A supported height adjustment preserves every sublevel
whose boundary height is outside the open support window. -/
theorem height_sublevels_eq_outside_open_height_window
    (f g : M → ℝ) {K : Set M} {a b t : ℝ}
    (hEq : EqOn g f Kᶜ) (hF : MapsTo f K (Ioo a b)) (hG : MapsTo g K (Ioo a b))
    (ht : t ≤ a ∨ b ≤ t) : g ⁻¹' Iic t = f ⁻¹' Iic t := by
  ext x
  change g x ≤ t ↔ f x ≤ t
  by_cases hx : x ∈ K
  · rcases ht with ht | ht
    · exact iff_of_false (ht.trans_lt (hG hx).1).not_ge (ht.trans_lt (hF hx).1).not_ge
    · exact iff_of_true ((hG hx).2.le.trans ht) ((hF hx).2.le.trans ht)
  · rw [hEq hx]

end

end Uniruledness.AbelianCover
