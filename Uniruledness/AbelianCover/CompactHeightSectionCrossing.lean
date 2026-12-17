import Uniruledness.AbelianCover.CompactGradientOrbitLimits
import Uniruledness.AbelianCover.FlowTransportBetweenHeightSections

/-! A common nondecreasing flow meets two transverse
height sections when the regions between them are compact
and contain no zero of the two height slopes. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 4500000 in
/-- A trajectory through a section for the first height
must meet the second section if it cannot remain in either
compact region between the two sections. -/
theorem exists_common_flow_hit_between_compact_height_sections
    (f g : M → ℝ) (hf : ContMDiff (Model D) R ∞ f) (hg : ContMDiff (Model D) R ∞ g)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (Φ : M × ℝ → M) (hΦ : Continuous Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hfNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    (hgNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R g y (W y))
    {b c : ℝ}
    (hUpper : IsCompact (f ⁻¹' Ici b ∩ g ⁻¹' Iic c))
    (hLower : IsCompact (f ⁻¹' Iic b ∩ g ⁻¹' Ici c))
    (hPos : ∀ y ∈ (f ⁻¹' Ici b ∩ g ⁻¹' Iic c) ∪ (f ⁻¹' Iic b ∩ g ⁻¹' Ici c),
      (0 : ℝ) < mfderiv (Model D) R g y (W y))
    {x : M} (hx : f x = b) : ∃ t : ℝ, g (Φ (x, t)) = c := by
  by_contra hn
  let k (t : ℝ) := g (Φ (x, t))
  have hk : Continuous k := hg.continuous.comp (hΦ.comp (continuous_const.prodMk continuous_id))
  have hMonoG : Monotone k := monotone_height_of_gradientLikeFlow g
    (hg.mdifferentiable (by simp)) W Φ hFlow hgNonneg x
  have hMonoF : Monotone (fun t => f (Φ (x, t))) := monotone_height_of_gradientLikeFlow f
    (hf.mdifferentiable (by simp)) W Φ hFlow hfNonneg x
  have hF₀ : f (Φ (x, 0)) = b := (congrArg f (hZero x)).trans hx
  have hSide : (∀ t, k t < c) ∨ (∀ t, c < k t) := by
    rcases lt_or_gt_of_ne (show k 0 ≠ c from fun h => hn ⟨0, h⟩) with hlt | hgt
    · left
      intro t
      by_contra! ht
      have hTime : 0 ≤ t := le_of_not_gt (fun h => ht.not_gt ((hMonoG h.le).trans_lt hlt))
      obtain ⟨s, _, hs⟩ := intermediate_value_Icc hTime hk.continuousOn
        (show c ∈ Icc (k 0) (k t) from ⟨hlt.le, ht⟩)
      exact hn ⟨s, hs⟩
    · right
      intro t
      by_contra! ht
      have hTime : t ≤ 0 := le_of_not_gt (fun h => ht.not_gt (hgt.trans_le (hMonoG h.le)))
      obtain ⟨s, _, hs⟩ := intermediate_value_Icc hTime hk.continuousOn
        (show c ∈ Icc (k t) (k 0) from ⟨ht, hgt.le⟩)
      exact hn ⟨s, hs⟩
  rcases hSide with hLt | hGt
  · have hBound : BddAbove (range k) := ⟨c, by rintro _ ⟨t, rfl⟩; exact (hLt t).le⟩
    have hLim := tendsto_atTop_ciSup hMonoG hBound
    have hStay : ∀ᶠ t in atTop, Φ (x, t) ∈ f ⁻¹' Ici b ∩ g ⁻¹' Iic c := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact ⟨hF₀.symm.trans_le (hMonoF ht), (hLt t).le⟩
    have hMap : map (fun t : ℝ => Φ (x, t)) atTop ≤ 𝓟 (f ⁻¹' Ici b ∩ g ⁻¹' Iic c) :=
      le_principal_iff.mpr hStay
    obtain ⟨y, hy, hPt⟩ := hUpper.exists_mapClusterPt hMap
    have hZeroSlope := (gradient_orbit_cluster_height_slope_eq_zero g hg W Φ hΦ hZero hFlow hAdd atTop
      (fun s => tendsto_atTop_add_const_right _ s tendsto_id) hLim hPt).2
    exact (hPos y (Or.inl hy)).ne' hZeroSlope
  · have hBound : BddBelow (range k) := ⟨c, by rintro _ ⟨t, rfl⟩; exact (hGt t).le⟩
    have hLim := tendsto_atBot_ciInf hMonoG hBound
    have hStay : ∀ᶠ t in atBot, Φ (x, t) ∈ f ⁻¹' Iic b ∩ g ⁻¹' Ici c := by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      exact ⟨(hMonoF ht).trans_eq hF₀, (hGt t).le⟩
    have hMap : map (fun t : ℝ => Φ (x, t)) atBot ≤ 𝓟 (f ⁻¹' Iic b ∩ g ⁻¹' Ici c) :=
      le_principal_iff.mpr hStay
    obtain ⟨y, hy, hPt⟩ := hLower.exists_mapClusterPt hMap
    have hZeroSlope := (gradient_orbit_cluster_height_slope_eq_zero g hg W Φ hΦ hZero hFlow hAdd atBot
      (fun s => tendsto_atBot_add_const_right _ s tendsto_id) hLim hPt).2
    exact (hPos y (Or.inr hy)).ne' hZeroSlope

variable [FiniteDimensional ℝ D]

/-- When two heights coincide off a compact set, positivity
between two transverse sections suffices for smooth
transport between the sections in both directions. -/
theorem exists_flow_partial_diffeomorph_between_compact_height_sections
    (f g : M → ℝ) (hf : ContMDiff (Model D) R ∞ f) (hg : ContMDiff (Model D) R ∞ g)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞ (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hfNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    (hgNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R g y (W y))
    {K : Set M} (hK : IsCompact K) (hOff : EqOn g f Kᶜ)
    (b c : ℝ)
    (hfSlope : ∀ y, f y = b → (0 : ℝ) < mfderiv (Model D) R f y (W y))
    (hgSlope : ∀ y, g y = c → (0 : ℝ) < mfderiv (Model D) R g y (W y))
    (hPos : ∀ y ∈ (f ⁻¹' Ici b ∩ g ⁻¹' Iic c) ∪ (f ⁻¹' Iic b ∩ g ⁻¹' Ici c),
      (0 : ℝ) < mfderiv (Model D) R f y (W y) ∧
      (0 : ℝ) < mfderiv (Model D) R g y (W y)) :
    ∃ S : OpenPartialHomeomorph M M,
      f ⁻¹' {b} ⊆ S.source ∧ g ⁻¹' {c} ⊆ S.target ∧
      ContMDiffOn (Model D) (Model D) ∞ S S.source ∧
      ContMDiffOn (Model D) (Model D) ∞ S.symm S.target ∧
      (∀ y ∈ S.source, g (S y) - c = f y - b ∧ ∃ t, S y = Φ (y, t)) ∧
      ∀ y ∈ S.target, ∃ t, S.symm y = Φ (y, t) := by
  have hUpper : IsCompact (f ⁻¹' Ici b ∩ g ⁻¹' Iic c) := by
    apply (hK.union (hCompact b c)).of_isClosed_subset
      ((isClosed_Ici.preimage hf.continuous).inter (isClosed_Iic.preimage hg.continuous))
    intro y hy
    by_cases h : y ∈ K
    · exact Or.inl h
    · exact Or.inr ⟨hy.1, show f y ≤ c from (hOff h) ▸ hy.2⟩
  have hLower : IsCompact (f ⁻¹' Iic b ∩ g ⁻¹' Ici c) := by
    apply (hK.union (hCompact c b)).of_isClosed_subset
      ((isClosed_Iic.preimage hf.continuous).inter (isClosed_Ici.preimage hg.continuous))
    intro y hy
    by_cases h : y ∈ K
    · exact Or.inl h
    · exact Or.inr ⟨show c ≤ f y from (hOff h) ▸ hy.2, hy.1⟩
  have hfHit (y : M) (hy : f y = b) : ∃ t, g (Φ (y, t)) = c :=
    exists_common_flow_hit_between_compact_height_sections f g hf hg W Φ hΦ.continuous
      hZero hFlow hAdd hfNonneg hgNonneg hUpper hLower (fun z hz => (hPos z hz).2) hy
  have hgHit (y : M) (hy : g y = c) : ∃ t, f (Φ (y, t)) = b :=
    exists_common_flow_hit_between_compact_height_sections g f hg hf W Φ hΦ.continuous
      hZero hFlow hAdd hgNonneg hfNonneg
      ((inter_comm _ _).symm ▸ hLower) ((inter_comm _ _).symm ▸ hUpper)
      (fun z hz => (hPos z (hz.elim (fun h => Or.inr ⟨h.2, h.1⟩)
        (fun h => Or.inl ⟨h.2, h.1⟩))).1) hy
  exact exists_flow_partial_diffeomorph_between_height_sections f g hf hg W hW Φ hΦ hZero hFlow hAdd
    hfNonneg hgNonneg b c hfSlope hgSlope hfHit hgHit

end

end Uniruledness.AbelianCover
