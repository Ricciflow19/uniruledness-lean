import Uniruledness.AbelianCover.CompactOrbitInterfaceSelection
import Uniruledness.AbelianCover.OrbitTubeInterfaceGerms
import Uniruledness.AbelianCover.DoubleEndedRegularMorseTube

/-! One separable chart along a compact connecting orbit
from its regular height tubes and radial endpoint charts. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E V D F₀ F₁ M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [TopologicalSpace M] [ChartedSpace D M] [T2Space M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev I := Model (ℝ × (E × V))
private abbrev J := (Model ℝ).prod (Model (E × V))
private abbrev Coord := ℝ × (E × V)

set_option maxHeartbeats 9800000 in
set_option maxRecDepth 1600 in
/-- Radial endpoint charts with a shared transverse
quadratic form glue to the regular orbit tube. The new
chart contains a uniform transverse disk along the entire
closed connecting arc. -/
theorem exists_separable_tube_along_compact_orbit
    (hDim : 1 < Module.finrank ℝ (E × V)) (hNontrivial : Nontrivial E ∨ Nontrivial V)
    (f : M → ℝ) (p q : M) {m : ℝ} (hpm : f p < m) (hmq : m < f q)
    (γ Γ : ℝ → M) (hΓ : InjOn Γ (Icc 0 1))
    (hCore : ∀ t ∈ Ioo (0 : ℝ) 1, Γ t = γ (connectingOrbitCompactHeight (f p) (f q) t))
    (c₀ : OpenPartialHomeomorph M F₀) (c₁ : OpenPartialHomeomorph M F₁)
    (hc₀ : ContMDiffOn (Model D) (Model F₀) ∞ c₀ c₀.source)
    (hci₀ : ContMDiffOn (Model F₀) (Model D) ∞ c₀.symm c₀.target)
    (hc₁ : ContMDiffOn (Model D) (Model F₁) ∞ c₁ c₁.source)
    (hci₁ : ContMDiffOn (Model F₁) (Model D) ∞ c₁.symm c₁.target)
    (hp : p ∈ c₀.source) (hq : q ∈ c₁.source) (hp₀ : c₀ p = 0) (hq₀ : c₁ q = 0)
    (L₀ : Coord (E := E) (V := V) ≃L[ℝ] F₀) (L₁ : Coord (E := E) (V := V) ≃L[ℝ] F₁)
    (hEnd₀ : Γ =ᶠ[𝓝 0] fun t => c₀.symm (L₀ (connectingOrbitInitialRadius (f p) (f q) t, 0)))
    (hEnd₁ : Γ =ᶠ[𝓝 1] fun t => c₁.symm (L₁ (connectingOrbitTerminalRadius (f p) (f q) t, 0)))
    (hHeight₀ : ∀ z, L₀ z ∈ c₀.target →
      f (c₀.symm (L₀ z)) = f p + z.1 ^ 2 + quadraticMorseFunction z.2)
    (hHeight₁ : ∀ z, L₁ z ∈ c₁.target →
      f (c₁.symm (L₁ z)) = f q - z.1 ^ 2 + quadraticMorseFunction z.2)
    (hRegular : ∀ l u : ℝ, f p < l → l < m → m < u → u < f q →
      ∃ C : OpenPartialHomeomorph (Coord (E := E) (V := V)) M,
        ContMDiffOn (J (E := E) (V := V)) (Model D) ∞ C C.source ∧
        ContMDiffOn (Model D) (J (E := E) (V := V)) ∞ C.symm C.target ∧
        (∀ z ∈ C.source, f (C z) = z.1) ∧
        ∀ t ∈ Ioo l u, (t, 0) ∈ C.source ∧ C (t, 0) = γ t) :
    ∃ (r : ℝ) (U : Set ℝ) (T : OpenPartialHomeomorph (Coord (E := E) (V := V)) M),
      0 < r ∧ IsOpen U ∧ Icc 0 1 ⊆ U ∧ T.source = U ×ˢ ball 0 r ∧
      ContMDiffOn (I (E := E) (V := V)) (Model D) ∞ T T.source ∧
      ContMDiffOn (Model D) (I (E := E) (V := V)) ∞ T.symm T.target ∧
      (∀ t ∈ Icc (0 : ℝ) 1, T (t, 0) = Γ t) ∧
      (∀ z ∈ T.source, f (T z) = connectingOrbitCompactHeight (f p) (f q) z.1 + quadraticMorseFunction z.2) ∧
      ((fun t : ℝ => T (t, 0)) =ᶠ[𝓝 0] Γ) ∧ ((fun t : ℝ => T (t, 0)) =ᶠ[𝓝 1] Γ) ∧
      ∃ A : (E × V) ≃L[ℝ] (E × V),
        (∀ z, quadraticMorseFunction (A z) = quadraticMorseFunction z) ∧
        (T : Coord (E := E) (V := V) → M) =ᶠ[𝓝 ((1 : ℝ), 0)]
          fun z => c₁.symm (L₁ (connectingOrbitTerminalRadius (f p) (f q) z.1, A z.2)) := by
  have hOrder := hpm.trans hmq
  let h := connectingOrbitCompactHeight (f p) (f q)
  let Q := quadraticMorseFunction (E := E) (V := V)
  have hQ : ContDiff ℝ ∞ Q := (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)
  have hQ₀ : Q 0 = 0 := by simp [Q, quadraticMorseFunction]
  obtain ⟨P₀, P₁, hpP, hqP, hP₀Eq, hP₁Eq, hP₀, hPi₀, hP₁, hPi₁⟩ :=
    exists_connectingOrbit_radial_parameter_charts hOrder
  obtain ⟨H, hHS, _, hHEq, hH, hHi⟩ := exists_connectingOrbit_regular_parameter_chart hOrder
  have hHE (s : ℝ) : H s = h s := congrFun hHEq s
  have h₀ (t : ℝ) (_ : t ∈ P₀.source) : h t = f p + (1 : ℝ) * (P₀ t) ^ 2 := by
    rw [hP₀Eq, one_mul]
    exact connectingOrbitCompactHeight_initial hOrder.le t
  have h₁ (t : ℝ) (_ : t ∈ P₁.source) : h t = f q + (-1 : ℝ) * (P₁ t) ^ 2 := by
    rw [hP₁Eq, neg_one_mul, ← sub_eq_add_neg]
    exact connectingOrbitCompactHeight_terminal hOrder.le t
  obtain ⟨T₀, S₀, hT₀S, hT₀, hTi₀, hS₀, hSi₀, hT₀Eq, hT₀Height, hS₀Height, hBridge₀, _⟩ :=
    exists_morse_endpoint_parameter_and_regular_charts f c₀ hc₀ hci₀ L₀ P₀ hP₀ hPi₀
      Q hQ h (f p) 1 one_ne_zero h₀ (by simpa only [one_mul] using hHeight₀)
  obtain ⟨T₁, S₁, hT₁S, hT₁, hTi₁, hS₁, hSi₁, hT₁Eq, hT₁Height, hS₁Height, hBridge₁, _⟩ :=
    exists_morse_endpoint_parameter_and_regular_charts f c₁ hc₁ hci₁ L₁ P₁ hP₁ hPi₁
      Q hQ h (f q) (-1) (by norm_num) h₁ (by simpa only [neg_one_mul, ← sub_eq_add_neg] using hHeight₁)
  have hAt₀ : ((0 : ℝ), (0 : E × V)) ∈ T₀.source := by
    rw [hT₀S]
    refine ⟨hpP, ?_⟩
    rw [hP₀Eq, connectingOrbitInitialRadius_zero]
    change L₀ 0 ∈ c₀.target
    rw [map_zero, ← hp₀]
    exact c₀.map_source hp
  have hAt₁ : ((1 : ℝ), (0 : E × V)) ∈ T₁.source := by
    rw [hT₁S]
    refine ⟨hqP, ?_⟩
    rw [hP₁Eq, connectingOrbitTerminalRadius_one]
    change L₁ 0 ∈ c₁.target
    rw [map_zero, ← hq₀]
    exact c₁.map_source hq
  let ι (s : ℝ) : Coord (E := E) (V := V) := (s, 0)
  have hι : Continuous ι := continuous_id.prodMk continuous_const
  have hh : Continuous h := (contDiff_connectingOrbitCompactHeight hOrder.le).continuous
  have hOpen₀ : IsOpen {s : ℝ | h s < m} := isOpen_lt hh continuous_const
  have hOpen₁ : IsOpen {s : ℝ | m < h s} := isOpen_lt continuous_const hh
  have hm₀ : (0 : ℝ) ∈ {s : ℝ | h s < m} := by
    change h 0 < m
    rw [show h 0 = f p from connectingOrbitCompactHeight_zero _ _]
    exact hpm
  have hm₁ : (1 : ℝ) ∈ {s : ℝ | m < h s} := by
    change m < h 1
    rw [show h 1 = f q from connectingOrbitCompactHeight_one _ _]
    exact hmq
  have hNear₀ : ∀ᶠ s in 𝓝 (0 : ℝ), (s, 0) ∈ T₀.source ∧ T₀ (s, 0) = Γ s ∧ h s < m := by
    filter_upwards [(T₀.open_source.preimage hι).eventually_mem hAt₀, hEnd₀,
      hOpen₀.eventually_mem hm₀] with s hs he hm
    refine ⟨hs, ?_, hm⟩
    rw [hT₀Eq, hP₀Eq]
    exact he.symm
  have hNear₁ : ∀ᶠ s in 𝓝 (1 : ℝ), (s, 0) ∈ T₁.source ∧ T₁ (s, 0) = Γ s ∧ m < h s := by
    filter_upwards [(T₁.open_source.preimage hι).eventually_mem hAt₁, hEnd₁,
      hOpen₁.eventually_mem hm₁] with s hs he hm
    refine ⟨hs, ?_, hm⟩
    rw [hT₁Eq, hP₁Eq]
    exact he.symm
  obtain ⟨s₀, s₁, hs₀, hs₀₁, hs₁, hK₀, hK₁, hNearS₀, hNearS₁⟩ :=
    exists_compact_orbit_interface_parameters _ _ hNear₀ hNear₁
  have hs₀I : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨hs₀, hs₀₁.trans hs₁⟩
  have hs₁I : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨hs₀.trans hs₀₁, hs₁⟩
  have hs₀H : s₀ ∈ H.source := hHS.symm ▸ hs₀I
  have hs₁H : s₁ ∈ H.source := hHS.symm ▸ hs₁I
  have hLeft : f p < H s₀ := hHE s₀ ▸ (connectingOrbitCompactHeight_between hOrder hs₀I).1
  have hRight : H s₁ < f q := hHE s₁ ▸ (connectingOrbitCompactHeight_between hOrder hs₁I).2
  have hLeftM : H s₀ < m := (hHE s₀).symm ▸ (hK₀ s₀ ⟨hs₀.le, le_rfl⟩).2.2
  have hRightM : m < H s₁ := (hHE s₁).symm ▸ (hK₁ s₁ ⟨le_rfl, hs₁.le⟩).2.2
  let l := (f p + H s₀) / 2
  let u := (H s₁ + f q) / 2
  have hl₀ : f p < l := by dsimp [l]; linarith
  have hl : l < H s₀ := by dsimp [l]; linarith
  have hu : H s₁ < u := by dsimp [u]; linarith
  have hu₀ : u < f q := by dsimp [u]; linarith
  obtain ⟨C, hC, hCi, hCH, hCC⟩ := hRegular l u hl₀ (hl.trans hLeftM) (hRightM.trans hu) hu₀
  have hPpos₀ {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < P₀ s :=
    (congrFun hP₀Eq s).symm ▸ connectingOrbitInitialRadius_pos hOrder hs.1
  have hPpos₁ {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < P₁ s :=
    (congrFun hP₁Eq s).symm ▸ connectingOrbitTerminalRadius_pos hOrder hs.2
  have hRegular₀ : ∀ᶠ s in 𝓝 s₀, (H s, 0) ∈ S₀.source ∧ S₀ (H s, 0) = γ (H s) := by
    filter_upwards [hNearS₀, isOpen_Ioo.eventually_mem hs₀I] with s hs hsI
    have he := hBridge₀ (s, 0) hs.1 (hPpos₀ hsI)
    change (h s + Q 0, 0) ∈ S₀.source ∧ S₀ (h s + Q 0, 0) = T₀ (s, 0) at he
    simp only [hQ₀, add_zero] at he
    rw [hHE s]
    exact ⟨he.1, he.2.trans (hs.2.1.trans (hCore s hsI))⟩
  have hRegular₁ : ∀ᶠ s in 𝓝 s₁, (H s, 0) ∈ S₁.source ∧ S₁ (H s, 0) = γ (H s) := by
    filter_upwards [hNearS₁, isOpen_Ioo.eventually_mem hs₁I] with s hs hsI
    have he := hBridge₁ (s, 0) hs.1 (hPpos₁ hsI)
    change (h s + Q 0, 0) ∈ S₁.source ∧ S₁ (h s + Q 0, 0) = T₁ (s, 0) at he
    simp only [hQ₀, add_zero] at he
    rw [hHE s]
    exact ⟨he.1, he.2.trans (hs.2.1.trans (hCore s hsI))⟩
  have hCenter₀ := eventually_height_tube_centers_agree H hs₀H C S₀ γ
    ((isOpen_Ioo.eventually_mem ⟨hl, hLeftM.trans (hRightM.trans hu)⟩).mono hCC) hRegular₀
  have hCenter₁ := eventually_height_tube_centers_agree H hs₁H C S₁ γ
    ((isOpen_Ioo.eventually_mem ⟨hl.trans (hLeftM.trans hRightM), hu⟩).mono hCC) hRegular₁
  have hCS : Icc (H s₀) (H s₁) ×ˢ ({0} : Set (E × V)) ⊆ C.source := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩
    change w = 0 at hw
    subst w
    exact (hCC t ⟨hl.trans_le ht.1, ht.2.trans_lt hu⟩).1
  have hS₀' := hS₀.comp (contMDiff_height_product_to_normed_id.contMDiffOn) (mapsTo_id _)
  have hS₁' := hS₁.comp (contMDiff_height_product_to_normed_id.contMDiffOn) (mapsTo_id _)
  have hSi₀' := contMDiff_height_normed_to_product_id.comp_contMDiffOn hSi₀
  have hSi₁' := contMDiff_height_normed_to_product_id.comp_contMDiffOn hSi₁
  obtain ⟨A, rMid, uMid, hMidT, hA, hrMid, _, hMidCover, hTA, hS, hSi, hSHeight, hSMid, hSNear₀, hSNear₁⟩ :=
    exists_double_ended_regular_morse_tube hDim hNontrivial f C S₀ S₁ hC hCi hS₀' hSi₀' hS₁' hSi₁'
      hCH hS₀Height hS₁Height (hLeftM.trans hRightM) hCS hCenter₀ hCenter₁
  let R := ((Homeomorph.refl ℝ).prodCongr A.toHomeomorph).toOpenPartialHomeomorph
  let T₁' := R.trans T₁
  have hR : ContMDiff (I (E := E) (V := V)) (I (E := E) (V := V)) ∞ R :=
    (contDiff_fst.prodMk (A.toContinuousLinearMap.contDiff.comp contDiff_snd)).contMDiff
  have hRi : ContMDiff (I (E := E) (V := V)) (I (E := E) (V := V)) ∞ R.symm :=
    (contDiff_fst.prodMk (A.symm.toContinuousLinearMap.contDiff.comp contDiff_snd)).contMDiff
  have hT₁' : ContMDiffOn (I (E := E) (V := V)) (Model D) ∞ T₁' T₁'.source :=
    hT₁.comp hR.contMDiffOn inter_subset_right
  have hTi₁' : ContMDiffOn (Model D) (I (E := E) (V := V)) ∞ T₁'.symm T₁'.target :=
    hRi.comp_contMDiffOn (hTi₁.mono inter_subset_left)
  have hT₁'H (z : Coord (E := E) (V := V)) (hz : z ∈ T₁'.source) :
      f (T₁' z) = H z.1 + Q z.2 := by
    change f (T₁ (z.1, A z.2)) = _
    have hzR : (z.1, A z.2) ∈ T₁.source := hz.2
    rw [hT₁Height _ hzR, hHE, show Q (A z.2) = Q z.2 from hA z.2]
  have hK₁' (t : ℝ) (ht : t ∈ Icc s₁ 1) : (t, 0) ∈ T₁'.source ∧ T₁' (t, 0) = Γ t := by
    refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
    · change (t, A 0) ∈ T₁.source
      rw [map_zero]
      exact (hK₁ t ht).1
    · change T₁ (t, A 0) = Γ t
      rw [map_zero]
      exact (hK₁ t ht).2.1
  have hSMid' (t : ℝ) (ht : t ∈ Icc s₀ s₁) : (H t, 0) ∈ hMidT.source ∧ hMidT (H t, 0) = Γ t := by
    have hMono := (strictMonoOn_connectingOrbitCompactHeight hOrder).monotoneOn
    have hI : t ∈ Icc (0 : ℝ) 1 := ⟨hs₀.le.trans ht.1, ht.2.trans hs₁.le⟩
    have htH : H t ∈ Icc (H s₀) (H s₁) := by
      simp only [hHE]
      exact ⟨hMono (Ioo_subset_Icc_self hs₀I) hI ht.1, hMono hI (Ioo_subset_Icc_self hs₁I) ht.2⟩
    have htIn : H t ∈ Ioo l u := ⟨hl.trans_le htH.1, htH.2.trans_lt hu⟩
    refine ⟨?_, (hSMid _ htH).trans ((hCC (H t) htIn).2.trans ?_)⟩
    · rw [hTA]
      exact ⟨hMidCover htH, mem_ball_self hrMid⟩
    · rw [hHE]
      exact (hCore t ⟨hs₀.trans_le ht.1, ht.2.trans_lt hs₁⟩).symm
  have hP₀At : ContinuousAt P₀ s₀ := P₀.continuousOn.continuousAt
    (P₀.open_source.mem_nhds (show s₀ ∈ P₀.source from ((hT₀S ▸ (hK₀ s₀ ⟨hs₀.le, le_rfl⟩).1) :
      (s₀, (0 : E × V)) ∈ {z | z.1 ∈ P₀.source ∧ L₀ (P₀ z.1, z.2) ∈ c₀.target}).1))
  have hP₁At : ContinuousAt P₁ s₁ := P₁.continuousOn.continuousAt
    (P₁.open_source.mem_nhds (show s₁ ∈ P₁.source from ((hT₁S ▸ (hK₁ s₁ ⟨le_rfl, hs₁.le⟩).1) :
      (s₁, (0 : E × V)) ∈ {z | z.1 ∈ P₁.source ∧ L₁ (P₁ z.1, z.2) ∈ c₁.target}).1))
  have hLocal₀ : ∀ᶠ z : Coord (E := E) (V := V) in 𝓝 (s₀, 0), S₀ (H z.1 + Q z.2, z.2) = T₀ z := by
    have hP : Tendsto (fun z : Coord (E := E) (V := V) => P₀ z.1) (𝓝 (s₀, 0)) (𝓝 (P₀ s₀)) :=
      hP₀At.tendsto.comp continuousAt_fst.tendsto
    filter_upwards [T₀.open_source.eventually_mem (hK₀ s₀ ⟨hs₀.le, le_rfl⟩).1,
      hP.eventually (Ioi_mem_nhds (hPpos₀ hs₀I))] with z hz hpos
    rw [hHE]
    exact (hBridge₀ z hz hpos).2
  have hLocal₁ : ∀ᶠ z : Coord (E := E) (V := V) in 𝓝 (s₁, 0), S₁ (H z.1 + Q z.2, z.2) = T₁ z := by
    have hP : Tendsto (fun z : Coord (E := E) (V := V) => P₁ z.1) (𝓝 (s₁, 0)) (𝓝 (P₁ s₁)) :=
      hP₁At.tendsto.comp continuousAt_fst.tendsto
    filter_upwards [T₁.open_source.eventually_mem (hK₁ s₁ ⟨le_rfl, hs₁.le⟩).1,
      hP.eventually (Ioi_mem_nhds (hPpos₁ hs₁I))] with z hz hpos
    rw [hHE]
    exact (hBridge₁ z hz hpos).2
  have hMatch₀ := eventually_separable_endpoint_germ_from_height_germ H hs₀H hMidT T₀ S₀
    (ContinuousLinearEquiv.refl ℝ _) (fun _ => rfl) hSNear₀ hLocal₀
  have hMatch₁ := eventually_separable_endpoint_germ_from_height_germ H hs₁H hMidT T₁ S₁ A hA hSNear₁ hLocal₁
  obtain ⟨r, U, T, hr, hU, hKU, hTS, hT, hTi, hTMid, hTH, hTGerm₀, hTGerm₁⟩ :=
    exists_separable_morse_tube_from_aligned_height_chart f Γ hΓ H hHS hH hHi T₀ hMidT T₁'
      hT₀ hTi₀ (hS.comp contMDiff_height_normed_to_product_id.contMDiffOn (mapsTo_id _))
      (contMDiff_height_product_to_normed_id.comp_contMDiffOn hSi) hT₁' hTi₁' hs₀ hs₀₁ hs₁
      (fun t ht => ⟨(hK₀ t ht).1, (hK₀ t ht).2.1⟩) hSMid' hK₁' hMatch₀ hMatch₁
      (fun z hz => (hT₀Height z hz).trans (by rw [hHE])) hSHeight hT₁'H
  refine ⟨r, U, T, hr, hU, hKU, hTS, hT, hTi, hTMid, fun z hz => (hTH z hz).trans (by rw [hHE]), ?_, ?_, ⟨A, hA, ?_⟩⟩
  · filter_upwards [hι.continuousAt.eventually hTGerm₀, hNear₀] with t he ht
    exact he.trans ht.2.1
  · filter_upwards [hι.continuousAt.eventually hTGerm₁, hNear₁] with t he ht
    have he' : T (t, 0) = T₁ (t, A 0) := he
    rw [map_zero] at he'
    exact he'.trans ht.2.1
  · refine hTGerm₁.mono fun z hz => ?_
    change T z = T₁ (z.1, A z.2) at hz
    exact hz.trans ((hT₁Eq _).trans (by rw [hP₁Eq]))

end

end Uniruledness.AbelianCover
