import Uniruledness.AbelianCover.DefiniteExtendedMorseTubeCancellation

/-! Cancel a minimum and index-one point in an extended
separable tube, with both the old and new heights of the
support inside a prescribed open band. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D E V M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Subsingleton E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev R := Model ℝ

set_option maxHeartbeats 13000000 in
/-- A minimum and an index-one point in an extended
separable tube can be cancelled inside any height window
containing both critical values. Both heights take values
within the window on the compact support. -/
theorem exists_cancel_minimum_morse_tube_in_open_height_window
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f) (p q : M) (hpq : f p < f q)
    (T : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hT : ContMDiffOn (Model (ℝ × (E × V))) (Model D) ∞ T T.source)
    (hTi : ContMDiffOn (Model D) (Model (ℝ × (E × V))) ∞ T.symm T.target)
    {l u ρ a b : ℝ} (hl : l < 0) (hu : 1 < u) (hρ : 0 < ρ) (ha : a < f p) (hb : f q < b)
    (hDomain : Icc l u ×ˢ ball (0 : E × V) ρ ⊆ T.source)
    (hp : T (0, 0) = p) (hq : T (1, 0) = q)
    (hCrit : {y ∈ T.target | mfderiv (Model D) R f y = 0} = {p, q}) :
    let H := extendedConnectingOrbitHeight (f p) (f q) 1
    f q < H l → H u < f p → (∀ z ∈ T.source, f (T z) = H z.1 + quadraticMorseFunction z.2) →
    ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧
      (∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo a b) ∧ MapsTo g K (Ioo a b) ∧
        ∀ x ∈ K, mfderiv (Model D) R f x = 0 → x ∈ ({p, q} : Set M)) ∧
      {x | mfderiv (Model D) R g x = 0} = {x | mfderiv (Model D) R f x = 0} \ {p, q} := by
  dsimp only
  intro hL hU hProfile
  let H := extendedConnectingOrbitHeight (f p) (f q) 1
  have hH : ContDiff ℝ ∞ H := contDiff_extendedConnectingOrbitHeight hpq.le 1
  have hH₀ : H 0 = f p := by dsimp [H]; rw [extendedConnectingOrbitHeight_eq_compact (by norm_num),
    connectingOrbitCompactHeight_zero]
  have hH₁ : H 1 = f q := by dsimp [H]; rw [extendedConnectingOrbitHeight_eq_compact (by norm_num),
    connectingOrbitCompactHeight_one]
  obtain ⟨high, hhighq, hhigh⟩ := exists_between (lt_min hb hL)
  obtain ⟨low, hlow, hlowp⟩ := exists_between (max_lt ha hU)
  obtain ⟨l', hl', hlEq⟩ := intermediate_value_Icc' hl.le hH.continuous.continuousOn
    (show high ∈ Icc (H 0) (H l) from ⟨hH₀.trans_le (hpq.trans hhighq).le, hhigh.le.trans (min_le_right _ _)⟩)
  obtain ⟨u', hu', huEq⟩ := intermediate_value_Icc' hu.le hH.continuous.continuousOn
    (show low ∈ Icc (H u) (H 1) from ⟨(le_max_right _ _).trans hlow.le, hlowp.le.trans (hpq.le.trans_eq hH₁.symm)⟩)
  have hL' : l' < 0 := hl'.2.lt_of_ne (fun h => (hpq.trans hhighq).ne (hH₀.symm.trans (h ▸ hlEq)))
  have hU' : 1 < u' := hu'.1.lt_of_ne (fun h => (hlowp.trans hpq).ne ((h.symm ▸ huEq).symm.trans hH₁))
  have hlowa : a < low := (le_max_left _ _).trans_lt hlow
  have hhighb : high < b := hhigh.trans_le (min_le_left _ _)
  have hBnd (t : ℝ) (ht : t ∈ Icc l' u') : H t ∈ Icc low high := by
    by_cases ht₀ : t ≤ 0
    · have hAnti := (strictAntiOn_extendedConnectingOrbitHeight_left hpq 1).antitoneOn
      have hLo : H 0 ≤ H t := hAnti ht₀ (mem_Iic.mpr (le_rfl : (0 : ℝ) ≤ 0)) ht₀
      have hHi : H t ≤ H l' := hAnti hL'.le ht₀ ht.1
      exact ⟨hlowp.le.trans (hH₀.symm.trans_le hLo), hHi.trans_eq hlEq⟩
    · by_cases ht₁ : 1 ≤ t
      · have hAnti := (strictAntiOn_extendedConnectingOrbitHeight_right hpq 1).antitoneOn
        have hLo : H u' ≤ H t := hAnti ht₁ hU'.le ht.2
        have hHi : H t ≤ H 1 := hAnti (mem_Ici.mpr (le_rfl : (1 : ℝ) ≤ 1)) ht₁ ht₁
        exact ⟨huEq.symm.trans_le hLo, hHi.trans (hH₁.trans_le hhighq.le)⟩
      · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_not_ge ht₀, le_of_not_ge ht₁⟩
        have hMono := (strictMonoOn_connectingOrbitCompactHeight hpq).monotoneOn
        have hLo := hMono (left_mem_Icc.mpr zero_le_one) htI htI.1
        have hHi := hMono htI (right_mem_Icc.mpr zero_le_one) htI.2
        rw [connectingOrbitCompactHeight_zero] at hLo
        rw [connectingOrbitCompactHeight_one] at hHi
        change extendedConnectingOrbitHeight (f p) (f q) 1 t ∈ Icc low high
        rw [extendedConnectingOrbitHeight_eq_compact ⟨by linarith [htI.1], by linarith [htI.2]⟩]
        exact ⟨hlowp.le.trans hLo, hHi.trans hhighq.le⟩
  let r := min (ρ ^ 2 / 2) ((b - high) / 2)
  have hr : 0 < r := lt_min (half_pos (sq_pos_of_pos hρ)) (half_pos (sub_pos.mpr hhighb))
  have hrρ : r < ρ ^ 2 := (min_le_left _ _).trans_lt (half_lt_self (sq_pos_of_pos hρ))
  have hrb : high + r < b := by
    have h := min_le_right (ρ ^ 2 / 2) ((b - high) / 2)
    dsimp [r]
    linarith
  let A := Icc l' u' ×ˢ {w : E × V | morseTransverseRadiusSq w ≤ r}
  let K := T '' A
  have hDom : A ⊆ T.source := (Set.prod_mono (Icc_subset_Icc hl'.1 hu'.2)
    (morse_transverse_disk_subset_product_ball hρ hrρ)).trans hDomain
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_morse_transverse_disk r)).image_of_continuousOn
    (T.continuousOn.mono hDom)
  obtain ⟨β, hβ, hβSupp, hβNeg, hβDer⟩ := exists_smooth_lowering_of_extended_morse_height hpq
    zero_le_one hL' hU' (show H u' < f p from huEq.trans_lt hlowp)
  let χ (t : ℝ) := 1 - Real.smoothTransition (t / r)
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_id.div_const _))
  have hχ₀ : χ 0 = 1 := by simp [χ]
  have hχSupp (t : ℝ) (ht : r < t) : χ t = 0 := by
    have he := Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).2 (by simpa using ht.le))
    simp [χ, he]
  have hχAnti : Antitone χ := fun _ _ h =>
    sub_le_sub_left (Real.smoothTransition.monotone (div_le_div_of_nonneg_right h hr.le)) _
  have hχNonneg (t : ℝ) : 0 ≤ χ t := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hχLe (t : ℝ) : χ t ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have hβu : β u' = 0 := by
    have hEv : β =ᶠ[𝓝[>] u'] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hβSupp s (fun ht => hs.not_ge ht.2)
    exact tendsto_nhds_unique hβ.continuous.continuousWithinAt (tendsto_const_nhds.congr' hEv.symm)
  have hProfileMin (t : ℝ) (ht : t ∈ Icc l' u') : low ≤ H t + β t := by
    have hAnti : AntitoneOn (fun t => H t + β t) (Icc l' u') := by
      apply (strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (hH.continuous.add hβ.continuous).continuousOn ?_).antitoneOn
      intro t ht
      change deriv (H + β) t < 0
      rw [deriv_add (hH.differentiable (by simp) t) (hβ.differentiable (by simp) t)]
      exact hβDer t (interior_subset ht)
    have h := hAnti ht (right_mem_Icc.mpr (hL'.le.trans ((zero_le_one : (0 : ℝ) ≤ 1).trans hU'.le))) ht.2
    change H u' + β u' ≤ H t + β t at h
    rwa [huEq, hβu, add_zero] at h
  obtain ⟨g, hg, hEq, hForm, hRemoved⟩ :=
    exists_remove_critical_points_in_separable_height_tube_with_local_formula hf T hT hTi hDom
      H β χ hH hβ hχ hProfile hβSupp hχSupp hχ₀
      (fun _ _ _ _ h => (h (Subsingleton.elim _ _)).elim)
      (fun t _ w _ _ =>
        ne_of_gt (lt_of_lt_of_le (by norm_num) (mul_nonneg_of_nonpos_of_nonpos
          (hβNeg t) (hχAnti.deriv_nonpos (x := morseTransverseRadiusSq w)))))
      (fun t ht => (hβDer t ht).ne)
  have hG (z : ℝ × (E × V)) (hz : z ∈ A) : a < g (T z) ∧ g (T z) ≤ f (T z) := by
    have he : z.2.1 = 0 := Subsingleton.elim _ _
    have hLow := hProfileMin z.1 hz.1
    have hχ₁ := hχLe (morseTransverseRadiusSq z.2)
    have hβχ := mul_le_mul_of_nonpos_left hχ₁ (hβNeg z.1)
    rw [mul_one] at hβχ
    rw [hForm z (hDom hz), hProfile z (hDom hz), quadraticMorseFunction, he, norm_zero, zero_pow (by decide), sub_zero]
    refine ⟨by linarith [sq_nonneg ‖z.2.2‖], add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (hβNeg z.1) (hχNonneg _))⟩
  have hFUpper (z : ℝ × (E × V)) (hz : z ∈ A) : f (T z) < b := by
    rw [hProfile z (hDom hz)]
    have hRad : ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2 ≤ r := hz.2
    change H z.1 + (‖z.2.2‖ ^ 2 - ‖z.2.1‖ ^ 2) < b
    linarith [(hBnd z.1 hz.1).2, sq_nonneg ‖z.2.1‖]
  refine ⟨g, hg, ⟨K, hK, hEq, ?_, ?_, ?_⟩, hRemoved.trans ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    exact ⟨(hG z hz).1.trans_le (hG z hz).2, hFUpper z hz⟩
  · rintro y ⟨z, hz, rfl⟩
    exact ⟨(hG z hz).1, (hG z hz).2.trans_lt (hFUpper z hz)⟩
  · rintro _ ⟨z, hz, rfl⟩ h
    rw [← hCrit]
    exact ⟨T.map_source (hDom hz), h⟩
  · have hRad₀ : morseTransverseRadiusSq (0 : E × V) ≤ r := by simpa [morseTransverseRadiusSq] using hr.le
    have hPQ : ({p, q} : Set M) ⊆ K := by
      rintro x (rfl | rfl)
      · exact ⟨(0, 0), ⟨⟨hL'.le, zero_le_one.trans hU'.le⟩, hRad₀⟩, hp⟩
      · exact ⟨(1, 0), ⟨⟨hL'.le.trans zero_le_one, hU'.le⟩, hRad₀⟩, hq⟩
    ext x
    change (mfderiv (Model D) R f x = 0 ∧ x ∉ K) ↔ mfderiv (Model D) R f x = 0 ∧ x ∉ ({p, q} : Set M)
    refine ⟨fun ⟨hc, hn⟩ => ⟨hc, fun h => hn (hPQ h)⟩, fun ⟨hc, hn⟩ => ⟨hc, ?_⟩⟩
    rintro ⟨z, hz, rfl⟩
    apply hn
    rw [← hCrit]
    exact ⟨T.map_source (hDom hz), hc⟩

end

end Uniruledness.AbelianCover
