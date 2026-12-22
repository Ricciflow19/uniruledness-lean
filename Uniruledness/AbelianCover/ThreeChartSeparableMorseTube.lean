import Uniruledness.AbelianCover.CompactSeparableMorseTube

/-! Glue endpoint and regular charts which are already
expressed in the same separable orbit parameters. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E V D M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [T2Space M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev I := Model (ℝ × (E × V))

private inductive OrbitChart
  | initial
  | regular
  | terminal

set_option maxHeartbeats 6200000 in
/-- Three separable charts which agree near their two
regular interfaces glue over the compactified orbit.
Agreement is required only as a germ at the central point
of each interface. -/
theorem exists_three_chart_separable_morse_tube
    (f : M → ℝ) (h : ℝ → ℝ) (γ : ℝ → M) (hγ : InjOn γ (Icc 0 1))
    (T₀ C T₁ : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hT₀ : ContMDiffOn (I (E := E) (V := V)) (Model D) ∞ T₀ T₀.source)
    (hTi₀ : ContMDiffOn (Model D) (I (E := E) (V := V)) ∞ T₀.symm T₀.target)
    (hC : ContMDiffOn (I (E := E) (V := V)) (Model D) ∞ C C.source)
    (hCi : ContMDiffOn (Model D) (I (E := E) (V := V)) ∞ C.symm C.target)
    (hT₁ : ContMDiffOn (I (E := E) (V := V)) (Model D) ∞ T₁ T₁.source)
    (hTi₁ : ContMDiffOn (Model D) (I (E := E) (V := V)) ∞ T₁.symm T₁.target)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hK₀ : ∀ t ∈ Icc 0 a, (t, 0) ∈ T₀.source ∧ T₀ (t, 0) = γ t)
    (hKC : ∀ t ∈ Icc a b, (t, 0) ∈ C.source ∧ C (t, 0) = γ t)
    (hK₁ : ∀ t ∈ Icc b 1, (t, 0) ∈ T₁.source ∧ T₁ (t, 0) = γ t)
    (hNear₀ : (C : ℝ × (E × V) → M) =ᶠ[𝓝 (a, 0)] T₀)
    (hNear₁ : (C : ℝ × (E × V) → M) =ᶠ[𝓝 (b, 0)] T₁)
    (hQ₀ : ∀ z ∈ T₀.source, f (T₀ z) = h z.1 + quadraticMorseFunction z.2)
    (hQC : ∀ z ∈ C.source, f (C z) = h z.1 + quadraticMorseFunction z.2)
    (hQ₁ : ∀ z ∈ T₁.source, f (T₁ z) = h z.1 + quadraticMorseFunction z.2) :
    ∃ (r : ℝ) (U : Set ℝ) (S : OpenPartialHomeomorph (ℝ × (E × V)) M),
      0 < r ∧ IsOpen U ∧ Icc 0 1 ⊆ U ∧ S.source = U ×ˢ ball 0 r ∧
      ContMDiffOn (I (E := E) (V := V)) (Model D) ∞ S S.source ∧
      ContMDiffOn (Model D) (I (E := E) (V := V)) ∞ S.symm S.target ∧
      (∀ t ∈ Icc (0 : ℝ) 1, S (t, 0) = γ t) ∧
      (∀ z ∈ S.source, f (S z) = h z.1 + quadraticMorseFunction z.2) ∧
      ((S : ℝ × (E × V) → M) =ᶠ[𝓝 ((0 : ℝ), 0)] T₀) ∧
      ((S : ℝ × (E × V) → M) =ᶠ[𝓝 ((1 : ℝ), 0)] T₁) := by
  obtain ⟨δ₀, hδ₀, hBall₀⟩ := Metric.mem_nhds_iff.mp hNear₀
  obtain ⟨δ₁, hδ₁, hBall₁⟩ := Metric.mem_nhds_iff.mp hNear₁
  let δ := min δ₀ (min δ₁ ((b - a) / 3))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ (div_pos (sub_pos.mpr hab) (by norm_num)))
  have hδ₀' : δ ≤ δ₀ := min_le_left _ _
  have hδ₁' : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hSeparated : a + δ < b - δ := by
    have h := (min_le_right δ₀ _).trans (min_le_right δ₁ ((b - a) / 3))
    change δ ≤ (b - a) / 3 at h
    linarith
  let U₀ := T₀.source ∩ (Iio (a + δ) ×ˢ ball (0 : E × V) δ)
  let UC := C.source ∩ (Ioo (a - δ) (b + δ) ×ˢ ball (0 : E × V) δ)
  let U₁ := T₁.source ∩ (Ioi (b - δ) ×ˢ ball (0 : E × V) δ)
  let Tg : OrbitChart → OpenPartialHomeomorph (ℝ × (E × V)) M
    | .initial => T₀
    | .regular => C
    | .terminal => T₁
  let Ug : OrbitChart → Set (ℝ × (E × V))
    | .initial => U₀
    | .regular => UC
    | .terminal => U₁
  have hU (j : OrbitChart) : IsOpen (Ug j) := by
    cases j
    · exact T₀.open_source.inter (isOpen_Iio.prod isOpen_ball)
    · exact C.open_source.inter (isOpen_Ioo.prod isOpen_ball)
    · exact T₁.open_source.inter (isOpen_Ioi.prod isOpen_ball)
  have hSub (j : OrbitChart) : Ug j ⊆ (Tg j).source := by cases j <;> exact inter_subset_left
  have hSm (j : OrbitChart) : ContMDiffOn (I (E := E) (V := V)) (Model D) ∞ (Tg j) (Tg j).source := by
    cases j
    · exact hT₀
    · exact hC
    · exact hT₁
  have hInv (j : OrbitChart) : ContMDiffOn (Model D) (I (E := E) (V := V)) ∞ (Tg j).symm (Tg j).target := by
    cases j
    · exact hTi₀
    · exact hCi
    · exact hTi₁
  have hEq₀ : EqOn C T₀ (UC ∩ U₀) := by
    intro z hz
    have hl : a - δ < z.1 := hz.1.2.1.1
    have hu : z.1 < a + δ := hz.2.2.1
    have ht : z.1 ∈ ball a δ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hIn : z ∈ ball (a, (0 : E × V)) δ := by
      rw [← ball_prod_same]
      exact ⟨ht, hz.1.2.2⟩
    exact hBall₀ (ball_subset_ball hδ₀' hIn)
  have hEq₁ : EqOn C T₁ (UC ∩ U₁) := by
    intro z hz
    have hl : b - δ < z.1 := hz.2.2.1
    have hu : z.1 < b + δ := hz.1.2.1.2
    have ht : z.1 ∈ ball b δ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hIn : z ∈ ball (b, (0 : E × V)) δ := by
      rw [← ball_prod_same]
      exact ⟨ht, hz.1.2.2⟩
    exact hBall₁ (ball_subset_ball hδ₁' hIn)
  have hDisjoint (z : ℝ × (E × V)) (hz₀ : z ∈ U₀) (hz₁ : z ∈ U₁) : False :=
    (hz₁.2.1.trans hz₀.2.1).not_ge hSeparated.le
  have hAgree (i j : OrbitChart) : EqOn (Tg i) (Tg j) (Ug i ∩ Ug j) := by
    cases i <;> cases j
    · exact fun _ _ => rfl
    · exact fun z hz => (hEq₀ ⟨hz.2, hz.1⟩).symm
    · exact fun z hz => (hDisjoint z hz.1 hz.2).elim
    · exact hEq₀
    · exact fun _ _ => rfl
    · exact hEq₁
    · exact fun z hz => (hDisjoint z hz.2 hz.1).elim
    · exact fun z hz => (hEq₁ ⟨hz.2, hz.1⟩).symm
    · exact fun _ _ => rfl
  have hCover (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ j, (t, (0 : E × V)) ∈ Ug j := by
    by_cases hta : t ≤ a
    · exact ⟨.initial, ⟨(hK₀ t ⟨ht.1, hta⟩).1, hta.trans_lt (lt_add_of_pos_right _ hδ), mem_ball_self hδ⟩⟩
    by_cases htb : b ≤ t
    · exact ⟨.terminal, ⟨(hK₁ t ⟨htb, ht.2⟩).1, (sub_lt_self _ hδ).trans_le htb, mem_ball_self hδ⟩⟩
    have ht' : t ∈ Icc a b := ⟨(lt_of_not_ge hta).le, (lt_of_not_ge htb).le⟩
    exact ⟨.regular, ⟨(hKC t ht').1, ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, mem_ball_self hδ⟩⟩
  have hCenter (j : OrbitChart) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hz : (t, 0) ∈ Ug j) :
      Tg j (t, 0) = γ t := by
    cases j
    · by_cases hta : t ≤ a
      · exact (hK₀ t ⟨ht.1, hta⟩).2
      · have htb : t < b := hz.2.1.trans (hSeparated.trans (sub_lt_self _ hδ))
        have htC := hKC t ⟨(lt_of_not_ge hta).le, htb.le⟩
        have hIn : (t, (0 : E × V)) ∈ UC :=
          ⟨htC.1, ⟨by linarith [lt_of_not_ge hta], by linarith⟩, mem_ball_self hδ⟩
        exact (hEq₀ ⟨hIn, hz⟩).symm.trans htC.2
    · by_cases hta : t < a
      · have ht₀ := hK₀ t ⟨ht.1, hta.le⟩
        have hIn : (t, (0 : E × V)) ∈ U₀ :=
          ⟨ht₀.1, hta.trans (lt_add_of_pos_right _ hδ), mem_ball_self hδ⟩
        exact (hEq₀ ⟨hz, hIn⟩).trans ht₀.2
      · by_cases htb : t ≤ b
        · exact (hKC t ⟨le_of_not_gt hta, htb⟩).2
        · have ht₁ := hK₁ t ⟨(lt_of_not_ge htb).le, ht.2⟩
          have hIn : (t, (0 : E × V)) ∈ U₁ :=
            ⟨ht₁.1, (sub_lt_self _ hδ).trans (lt_of_not_ge htb), mem_ball_self hδ⟩
          exact (hEq₁ ⟨hz, hIn⟩).trans ht₁.2
    · by_cases htb : b ≤ t
      · exact (hK₁ t ⟨htb, ht.2⟩).2
      · have hta : a < t := (lt_add_of_pos_right _ hδ).trans (hSeparated.trans hz.2.1)
        have htC := hKC t ⟨hta.le, (lt_of_not_ge htb).le⟩
        have hIn : (t, (0 : E × V)) ∈ UC :=
          ⟨htC.1, ⟨by linarith, by linarith [lt_of_not_ge htb]⟩, mem_ball_self hδ⟩
        exact (hEq₁ ⟨hIn, hz⟩).symm.trans htC.2
  have hProfile (j : OrbitChart) (z : ℝ × (E × V)) (hz : z ∈ Ug j) :
      f (Tg j z) = h z.1 + quadraticMorseFunction z.2 := by
    cases j
    · exact hQ₀ z hz.1
    · exact hQC z hz.1
    · exact hQ₁ z hz.1
  obtain ⟨r, U, S, hr, hU', hKU, hSrc, hS, hSi, hMid, hHeight, hPatch⟩ :=
    exists_glued_separable_morse_tube f h Tg Ug hU hSub hSm hInv hAgree hProfile
      isCompact_Icc γ hγ hCover hCenter
  refine ⟨r, U, S, hr, hU', hKU, hSrc, hS, hSi, hMid, hHeight, ?_, ?_⟩
  · have ht : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hs : ((0 : ℝ), (0 : E × V)) ∈ S.source := hSrc.symm ▸ ⟨hKU ht, mem_ball_self hr⟩
    have htu : ((0 : ℝ), (0 : E × V)) ∈ U₀ :=
      ⟨(hK₀ 0 ⟨le_rfl, ha.le⟩).1, add_pos ha hδ, mem_ball_self hδ⟩
    filter_upwards [S.open_source.eventually_mem hs, (hU .initial).eventually_mem htu] with z hz hzu
    exact hPatch .initial ⟨hz, hzu⟩
  · have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    have hs : ((1 : ℝ), (0 : E × V)) ∈ S.source := hSrc.symm ▸ ⟨hKU ht, mem_ball_self hr⟩
    have htu : ((1 : ℝ), (0 : E × V)) ∈ U₁ :=
      ⟨(hK₁ 1 ⟨hb.le, le_rfl⟩).1, (sub_lt_self _ hδ).trans hb, mem_ball_self hδ⟩
    filter_upwards [S.open_source.eventually_mem hs, (hU .terminal).eventually_mem htu] with z hz hzu
    exact hPatch .terminal ⟨hz, hzu⟩

end

end Uniruledness.AbelianCover
