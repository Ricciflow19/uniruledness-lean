import Uniruledness.AbelianCover.MorseConnectionWithChangedHeight
import Uniruledness.AbelianCover.MorseMinimumCancellationInHeightWindow
import Uniruledness.AbelianCover.ExtendedSeparableTubeOfUniqueMorseConnection
import Uniruledness.AbelianCover.FiniteMorseFlowConnectionElimination

/-! Move a saddle with a unique descending branch to a
minimum down to its neighbor and cancel the pair in
the original open height band. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M D E D' E' : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] [Subsingleton D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev R := J ℝ

set_option maxHeartbeats 15300000 in
set_option maxRecDepth 1900 in
/-- Cancel a uniquely connected minimum and saddle with
compact support inside their original height band. The
saddle may pass intervening critical points whose flows
do not connect to it. All other critical germs are
preserved. -/
theorem exists_cancel_minimum_and_index_one_pair_by_height_lowering
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {x | mfderiv (J (I → ℝ)) R f x = 0}.Finite)
    (hDistinct : InjOn f {x | mfderiv (J (I → ℝ)) R f x = 0})
    (G : CompactGradientLikeFlow (D := I → ℝ) f)
    {a b : ℝ} (hPos : ∀ x, f x ∈ Icc a b → mfderiv (J (I → ℝ)) R f x ≠ 0 →
      (0 : ℝ) < mfderiv (J (I → ℝ)) R f x (G.field x))
    {p q : M} (hp : mfderiv (J (I → ℝ)) R f p = 0) (hq : mfderiv (J (I → ℝ)) R f q = 0)
    (hap : a < f p) (hpq : f p < f q) (hqb : f q < b)
    (hFixed : ∀ x, mfderiv (J (I → ℝ)) R f x = 0 → ∀ t, G.flow (x, t) = x)
    (hNo : ∀ x, mfderiv (J (I → ℝ)) R f x = 0 → f x ∈ Ioo (f p) (f q) → ¬ G.connects x q)
    {m : ℝ} (hm : m ∈ Ioo (f p) (f q))
    (hUnique : ∃! x, f x = m ∧ Tendsto (fun t => G.flow (x, t)) atBot (𝓝 p) ∧
      Tendsto (fun t => G.flow (x, t)) atTop (𝓝 q))
    {d : ℕ} (hd : 1 < d) (hDim : Fintype.card I = d + 1)
    (hDim₀ : finrank ℝ D + finrank ℝ E = d + 1)
    (hIndex : finrank ℝ D' = finrank ℝ D + 1) (hCoindex : finrank ℝ E = finrank ℝ E' + 1)
    (c₀ : OpenPartialHomeomorph M (D × E)) (c₁ : OpenPartialHomeomorph M (D' × E'))
    (hc₀ : ContMDiffOn (J (I → ℝ)) (J (D × E)) ∞ c₀ c₀.source)
    (hci₀ : ContMDiffOn (J (D × E)) (J (I → ℝ)) ∞ c₀.symm c₀.target)
    (hc₁ : ContMDiffOn (J (I → ℝ)) (J (D' × E')) ∞ c₁ c₁.source)
    (hci₁ : ContMDiffOn (J (D' × E')) (J (I → ℝ)) ∞ c₁.symm c₁.target)
    (hp₀ : c₀ p = 0) (hq₀ : c₁ q = 0)
    (hHeight₀ : ∀ y ∈ c₀.source, f y = f p + quadraticMorseFunction (c₀ y))
    (hHeight₁ : ∀ y ∈ c₁.source, f y = f q + quadraticMorseFunction (c₁ y))
    {U₀ U₁ : Set M} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hpU : p ∈ U₀) (hqU : q ∈ U₁)
    (hSub₀ : U₀ ⊆ c₀.source) (hSub₁ : U₁ ⊆ c₁.source)
    (hMatch₀ : ∀ y ∈ U₀, G.field y = morseChartGradientField c₀ y)
    (hMatch₁ : ∀ y ∈ U₁, G.field y = morseChartGradientField c₁ y) :
    ∃ g : M → ℝ, ContMDiff (J (I → ℝ)) R ∞ g ∧ (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
      (∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo a b) ∧ MapsTo g K (Ioo a b)) ∧
      {x | mfderiv (J (I → ℝ)) R g x = 0} = {x | mfderiv (J (I → ℝ)) R f x = 0} \ {p, q} ∧
      ∀ x ∈ {x | mfderiv (J (I → ℝ)) R g x = 0}, g =ᶠ[𝓝 x] f := by
  obtain ⟨g, hG, hGpq, hGq, hAdj⟩ := exists_lower_morse_value_adjacent_to_chosen_lower_point
    f hf hCompact hFinite hDistinct G.field G.smooth_field G.flow G.smooth_flow
    G.flow_zero G.integral_curve G.flow_add G.nonnegative_height hPos hp hq hap hpq hqb hFixed
    (fun x hx hxy y hy hn => hNo x hx hxy ⟨y, hn, hy⟩) c₁ hc₁ hci₁ hq₀ hHeight₁ hU₁ hqU hSub₁ hMatch₁
  have hgp : g p = f p := hG.other_values p hp (fun h => hpq.ne (congrArg f h))
  have hgpq : g p < g q := hgp.trans_lt hGpq
  have hap' : a < g p := hap.trans_eq hgp.symm
  have hqb' : g q < b := hGq.trans_lt hqb
  have hFiniteG : {x | mfderiv (J (I → ℝ)) R g x = 0}.Finite := hG.same_critical_set.symm ▸ hFinite
  have hNonneg (x : M) : (0 : ℝ) ≤ mfderiv (J (I → ℝ)) R g x (G.field x) := by
    obtain ⟨s, hs, he⟩ := hG.scale x
    rw [he]
    exact mul_nonneg hs.le (G.nonnegative_height x)
  have hPosG (x : M) (hx : x ∈ g ⁻¹' Icc a b) (hReg : mfderiv (J (I → ℝ)) R g x ≠ 0) :
      (0 : ℝ) < mfderiv (J (I → ℝ)) R g x (G.field x) := by
    have hx' : x ∈ f ⁻¹' Icc a b := hG.bands_eq.2 ▸ hx
    have hReg' : mfderiv (J (I → ℝ)) R f x ≠ 0 := by
      intro h
      apply hReg
      change x ∈ {y | mfderiv (J (I → ℝ)) R g y = 0}
      rw [hG.same_critical_set]
      exact h
    obtain ⟨s, hs, he⟩ := hG.scale x
    rw [he]
    exact mul_pos hs (hPos x hx' hReg')
  have hAround (x : M) (hx : g x ∈ Ioo (g p) (g q)) :
      (0 : ℝ) < mfderiv (J (I → ℝ)) R g x (G.field x) := by
    apply hPosG x ⟨hap'.le.trans hx.1.le, hx.2.le.trans hqb'.le⟩
    intro h
    rcases hAdj x h (Ioo_subset_Icc_self hx) with rfl | rfl
    · exact (lt_irrefl _ hx.1)
    · exact (lt_irrefl _ hx.2)
  let m' := (g p + g q) / 2
  have hm' : m' ∈ Ioo (g p) (g q) := by dsimp [m']; constructor <;> linarith
  have hSlope (x : M) (hx : g x = m') :
      (0 : ℝ) < mfderiv (J (I → ℝ)) R g x (G.field x) := hAround x (hx.symm ▸ hm')
  obtain ⟨x, ⟨hx, hxP, hxQ⟩, hX⟩ := exists_unique_connection_at_new_height_level_of_common_flow
    f g hf.continuous hG.smooth G.field G.flow G.smooth_flow.continuous G.flow_zero G.integral_curve
    G.flow_add hNonneg hm hm' hSlope hUnique
  have hMReg (y : M) (hy : g y = m') : mfderiv (J (I → ℝ)) R g y ≠ 0 := by
    intro he
    have hh := hSlope y hy
    rw [he, zero_apply] at hh
    exact (lt_irrefl 0) hh
  obtain ⟨B⟩ := exists_regularLevelAtlas g m' d hDim hG.smooth hMReg
  let ε := min (g p - a) (b - g q)
  have hε : 0 < ε := lt_min (sub_pos.mpr hap') (sub_pos.mpr hqb')
  have hWide : ∃ e > 0, ∀ y, g y ∈ Icc (g p - e) (g q + e) →
      mfderiv (J (I → ℝ)) R g y ≠ 0 → (0 : ℝ) < mfderiv (J (I → ℝ)) R g y (G.field y) := by
    refine ⟨ε, hε, fun y hy => hPosG y ?_⟩
    have h₁ := min_le_left (g p - a) (b - g q)
    have h₂ := min_le_right (g p - a) (b - g q)
    dsimp [ε] at hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨k₀, O₀, hk₀, hki₀, hpK, hKHeight₀, hO₀, hpO, hOK₀, hOKMatch₀⟩ :=
    exists_restricted_morse_chart_of_add_constant_germ f g G.field c₀ hc₀ hci₀ hp₀ hHeight₀
      hU₀ hpU hSub₀ hMatch₀ (hG.germs p hp)
  obtain ⟨k₁, O₁, hk₁, hki₁, hqK, hKHeight₁, hO₁, hqO, hOK₁, hOKMatch₁⟩ :=
    exists_restricted_morse_chart_of_add_constant_germ f g G.field c₁ hc₁ hci₁ hq₀ hHeight₁
      hU₁ hqU hSub₁ hMatch₁ (hG.germs q hq)
  obtain ⟨v, hv, l, u, ρ, O, Γ, T, hl, hu, hρ, _, hO, hSrc, hT, hTi, hpT, hqT, _, _,
    hProfile, hL, hU, _, _, hCritT, _, _⟩ :=
    exists_extended_separable_tube_of_unique_morse_connection g hG.smooth
      G.field G.smooth_field G.flow G.smooth_flow G.flow_zero G.integral_curve G.flow_add hNonneg
      (hG.compact_bands (g p) (g q)) hm'.1 hm'.2 ⟨x, hx⟩ hAround hxP hxQ
      (fun y hy hyP hyQ => hX y ⟨hy, hyP, hyQ⟩)
      (exists_wider_band_with_positive_regular_slope g (fun z => mfderiv (J (I → ℝ)) R g z (G.field z))
        hFiniteG hgpq hAdj hWide) B hd hDim₀ hIndex hCoindex
      k₀ k₁ hk₀ hki₀ hk₁ hki₁ hpK hqK hKHeight₀ hKHeight₁ hO₀ hO₁ hpO hqO hOK₀ hOK₁ hOKMatch₀ hOKMatch₁
  have hDomain : Icc l u ×ˢ ball (0 : D × OrthogonalTo v) ρ ⊆ T.source :=
    hSrc.symm ▸ prod_mono hO Subset.rfl
  obtain ⟨j, hj, ⟨L, hLCompact, hEq, hLg, hLj, hLCrit⟩, hCrit⟩ :=
    exists_cancel_minimum_morse_tube_in_open_height_window g hG.smooth p q hgpq T hT hTi
      hl hu hρ hap' hqb' hDomain hpT hqT hCritT hL hU hProfile
  have hCrit' : {x | mfderiv (J (I → ℝ)) R j x = 0} = {x | mfderiv (J (I → ℝ)) R f x = 0} \ {p, q} := by
    rw [hCrit, hG.same_critical_set]
  obtain ⟨K, hK, hOldEq, hFk, hGk⟩ := hG.support
  have hSupport : EqOn j f (K ∪ L)ᶜ := fun x hx =>
    (hEq (fun h => hx (Or.inr h))).trans (hOldEq (fun h => hx (Or.inl h)))
  have hComp (l u : ℝ) : IsCompact (j ⁻¹' Icc l u) := by
    apply ((hK.union hLCompact).union (hCompact l u)).of_isClosed_subset
      (isClosed_Icc.preimage hj.continuous)
    intro x hx
    by_cases h : x ∈ K ∪ L
    · exact Or.inl h
    · right
      change f x ∈ Icc l u
      rw [← hSupport h]
      exact hx
  refine ⟨j, hj, hComp, ⟨K ∪ L, hK.union hLCompact, hSupport, ?_, ?_⟩, hCrit', ?_⟩
  · intro y hy
    rcases hy with hy | hy
    · exact hFk hy
    · change y ∈ f ⁻¹' Ioo a b
      rw [← hG.bands_eq.1]
      exact hLg hy
  · intro y hy
    by_cases hyL : y ∈ L
    · exact hLj hyL
    · exact (hEq hyL).symm ▸ hGk (hy.resolve_right hyL)
  · intro y hy
    rw [hCrit'] at hy
    have hOrig : y ∈ {x | mfderiv (J (I → ℝ)) R g x = 0} := hG.same_critical_set.symm ▸ hy.1
    have hyL : y ∉ L := fun h => hy.2 (hLCrit y h hOrig)
    have hNear : j =ᶠ[𝓝 y] g := (hLCompact.isClosed.isOpen_compl.eventually_mem hyL).mono hEq
    obtain ⟨s, hs⟩ := hG.germs y hy.1
    have hyq : y ≠ q := fun h => hy.2 (Or.inr h)
    have hVal : g y = f y + s := hs.eq_of_nhds
    have hZero : s = 0 := by linarith [hVal, hG.other_values y hy.1 hyq]
    apply hNear.trans
    simpa only [hZero, add_zero] using hs

end

end Uniruledness.AbelianCover
