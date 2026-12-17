import Uniruledness.AbelianCover.SeparableTubeAlongCompactOrbit
import Uniruledness.AbelianCover.CenteredRegularOrbitTube
import Uniruledness.AbelianCover.CompactConnectingGradientOrbit
import Uniruledness.AbelianCover.AdjacentMorseAxisCoordinates

/-! A single separable chart along an actual connecting
trajectory between adjacent-index Morse points. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {I M E V E' V' : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ

omit [SigmaCompactSpace M] in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 1500 in
/-- Build a separable tube about a prescribed compact arc
of the connecting gradient orbit, using its radial germs. -/
theorem exists_separable_tube_of_connecting_gradient_arc
    (f : M → ℝ) (hf : ContMDiff (Model (I → ℝ)) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model (I → ℝ)) y)
    (hW : ContMDiff (Model (I → ℝ)) ((Model (I → ℝ)).prod (Model (I → ℝ))) ∞
      (fun y => TotalSpace.mk' (I → ℝ) y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model (I → ℝ)).prod R) (Model (I → ℝ)) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model (I → ℝ)) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model (I → ℝ)) R f y (W y))
    {p q : M} (hCompact : IsCompact (f ⁻¹' Icc (f p) (f q))) {m : ℝ} (hpm : f p < m) (hmq : m < f q)
    (x : {y : M // f y = m})
    (hPos : ∀ y, f y ∈ Ioo (f p) (f q) → (0 : ℝ) < mfderiv (Model (I → ℝ)) R f y (W y))
    (hP : Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p))
    (hQ : Tendsto (fun t => Φ (x.val, t)) atTop (𝓝 q))
    {d : ℕ} (B : RegularLevelAtlas (I := I) f m d) (hd : 1 < d)
    (hDim : finrank ℝ E + finrank ℝ V = d + 1)
    (hIndex : finrank ℝ E' = finrank ℝ E + 1) (hCoindex : finrank ℝ V = finrank ℝ V' + 1)
    (c₀ : OpenPartialHomeomorph M (E × V)) (c₁ : OpenPartialHomeomorph M (E' × V'))
    (hc₀ : ContMDiffOn (Model (I → ℝ)) (Model (E × V)) ∞ c₀ c₀.source)
    (hci₀ : ContMDiffOn (Model (E × V)) (Model (I → ℝ)) ∞ c₀.symm c₀.target)
    (hc₁ : ContMDiffOn (Model (I → ℝ)) (Model (E' × V')) ∞ c₁ c₁.source)
    (hci₁ : ContMDiffOn (Model (E' × V')) (Model (I → ℝ)) ∞ c₁.symm c₁.target)
    (hp₀ : c₀ p = 0) (hq₀ : c₁ q = 0)
    (hHeight₀ : ∀ y ∈ c₀.source, f y = f p + quadraticMorseFunction (c₀ y))
    (hHeight₁ : ∀ y ∈ c₁.source, f y = f q + quadraticMorseFunction (c₁ y))
    (hpSource : p ∈ c₀.source) (hqSource : q ∈ c₁.source)
    (v : V) (hv : ‖v‖ = 1) (w : E') (hw : ‖w‖ = 1)
    (Γ : ℝ → M) (hΓ : InjOn Γ (Icc 0 1))
    (hΓH : ∀ s ∈ Icc (0 : ℝ) 1, f (Γ s) = connectingOrbitCompactHeight (f p) (f q) s)
    (hΓOrbit : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ t, Γ s = Φ (x.val, t))
    (hΓEnd₀ : Γ =ᶠ[𝓝 0] fun s => c₀.symm (0, connectingOrbitInitialRadius (f p) (f q) s • v))
    (hΓEnd₁ : Γ =ᶠ[𝓝 1] fun s => c₁.symm (connectingOrbitTerminalRadius (f p) (f q) s • w, 0)) :
    ∃ (r : ℝ) (U : Set ℝ) (T : OpenPartialHomeomorph (ℝ × (E × OrthogonalTo v)) M),
      0 < r ∧ IsOpen U ∧ Icc 0 1 ⊆ U ∧ T.source = U ×ˢ ball 0 r ∧
      ContMDiffOn (Model (ℝ × (E × OrthogonalTo v))) (Model (I → ℝ)) ∞ T T.source ∧
      ContMDiffOn (Model (I → ℝ)) (Model (ℝ × (E × OrthogonalTo v))) ∞ T.symm T.target ∧
      (∀ s ∈ Icc (0 : ℝ) 1, T (s, 0) = Γ s) ∧
      (∀ z ∈ T.source,
        f (T z) = connectingOrbitCompactHeight (f p) (f q) z.1 + quadraticMorseFunction z.2) ∧
      ((fun t : ℝ => T (t, 0)) =ᶠ[𝓝 0] Γ) ∧ ((fun t : ℝ => T (t, 0)) =ᶠ[𝓝 1] Γ) ∧
      ∃ L : (ℝ × (E × OrthogonalTo v)) ≃L[ℝ] (E' × V'),
        (∀ t, L (t, 0) = (t • w, 0)) ∧
        (∀ t z, quadraticMorseFunction (L (t, z)) = -t ^ 2 + quadraticMorseFunction z) ∧
        (T : ℝ × (E × OrthogonalTo v) → M) =ᶠ[𝓝 ((1 : ℝ), 0)]
          fun z => c₁.symm (L (connectingOrbitTerminalRadius (f p) (f q) z.1, z.2)) := by
  obtain ⟨_, γ, _, _, _, _, hγInv⟩ :=
    exists_smooth_connecting_orbit_height_parametrization f hf W Φ hΦ x.val p q hFlow hNonneg hPos hP hQ
  have hΓCore (s : ℝ) (hs : s ∈ Ioo 0 1) :
      Γ s = γ (connectingOrbitCompactHeight (f p) (f q) s) := by
    obtain ⟨t, ht⟩ := hΓOrbit s hs
    have hfEq : f (Φ (x.val, t)) = connectingOrbitCompactHeight (f p) (f q) s :=
      (congrArg f ht).symm.trans (hΓH s (Ioo_subset_Icc_self hs))
    have htIn : f (Φ (x.val, t)) ∈ Ioo (f p) (f q) :=
      hfEq.symm ▸ connectingOrbitCompactHeight_between (hpm.trans hmq) hs
    exact ht.trans ((hγInv t htIn).2.symm.trans (congrArg γ hfEq))
  obtain ⟨L₀, L₁, hAxis, hSplit⟩ := exists_adjacent_quadraticMorse_axis_coordinates v hv w hw hIndex hCoindex
  let Z := E × OrthogonalTo v
  have hvne : v ≠ 0 := fun h => by simp [h] at hv
  let : Fact (finrank ℝ V = finrank ℝ V' + 1) := ⟨hCoindex⟩
  have hOrth : finrank ℝ (OrthogonalTo v) = finrank ℝ V' := Submodule.finrank_orthogonal_span_singleton hvne
  have hZ : finrank ℝ Z = d := by
    change finrank ℝ (E × OrthogonalTo v) = d
    rw [Module.finrank_prod, hOrth]
    omega
  have hZdim : 1 < finrank ℝ Z := hZ.symm ▸ hd
  have hNZ : Nontrivial E ∨ Nontrivial (OrthogonalTo v) := by
    by_cases hE : 0 < finrank ℝ E
    · exact Or.inl (nontrivial_of_finrank_pos hE)
    · have hPosOrth : 0 < finrank ℝ (OrthogonalTo v) := by omega
      exact Or.inr (nontrivial_of_finrank_pos hPosOrth)
  have hEnd₀ : Γ =ᶠ[𝓝 0] fun t => c₀.symm (L₀ (connectingOrbitInitialRadius (f p) (f q) t, 0)) := by
    filter_upwards [hΓEnd₀] with t ht
    rw [(hAxis _).1]
    exact ht
  have hEnd₁ : Γ =ᶠ[𝓝 1] fun t => c₁.symm (L₁ (connectingOrbitTerminalRadius (f p) (f q) t, 0)) := by
    filter_upwards [hΓEnd₁] with t ht
    rw [(hAxis _).2]
    exact ht
  have hSplit₀ (z : ℝ × Z) (hz : L₀ z ∈ c₀.target) :
      f (c₀.symm (L₀ z)) = f p + z.1 ^ 2 + quadraticMorseFunction z.2 := by
    rw [hHeight₀ _ (c₀.map_target hz), c₀.right_inv hz]
    have he := (hSplit z.1 z.2).1
    rw [Prod.mk.eta] at he
    linarith
  have hSplit₁ (z : ℝ × Z) (hz : L₁ z ∈ c₁.target) :
      f (c₁.symm (L₁ z)) = f q - z.1 ^ 2 + quadraticMorseFunction z.2 := by
    rw [hHeight₁ _ (c₁.map_target hz), c₁.right_inv hz]
    have he := (hSplit z.1 z.2).2
    rw [Prod.mk.eta] at he
    linarith
  have hReg (l u : ℝ) (hl₀ : f p < l) (hl : l < m) (hu : m < u) (hu₀ : u < f q) :
      ∃ C : OpenPartialHomeomorph (ℝ × Z) M,
        ContMDiffOn (R.prod (Model Z)) (Model (I → ℝ)) ∞ C C.source ∧
        ContMDiffOn (Model (I → ℝ)) (R.prod (Model Z)) ∞ C.symm C.target ∧
        (∀ z ∈ C.source, f (C z) = z.1) ∧
        ∀ s ∈ Ioo l u, (s, 0) ∈ C.source ∧ C (s, 0) = γ s := by
    have hPos' (y : M) (hy : f y ∈ Icc l u) : (0 : ℝ) < mfderiv (Model (I → ℝ)) R f y (W y) :=
      hPos y ⟨hl₀.trans_le hy.1, hy.2.trans_lt hu₀⟩
    obtain ⟨A, C, _, hA, hCS, hC, hCi, hCH, _, hCOrbit⟩ :=
      exists_centered_regular_orbit_tube f hf W hW Φ hΦ hZero hFlow hAdd hNonneg
        (hCompact.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
          (preimage_mono (Icc_subset_Icc hl₀.le hu₀.le))) hPos' ⟨hl, hu⟩ B hZ x
    refine ⟨C, hC, hCi, hCH, fun s hs => ?_⟩
    have hIn : (s, (0 : Z)) ∈ C.source := by rw [hCS]; exact ⟨hs, hA⟩
    obtain ⟨t, ht⟩ := hCOrbit s hs
    have hEq : f (Φ (x.val, t)) = s := ht ▸ hCH (s, 0) hIn
    have hVal : f (Φ (x.val, t)) ∈ Ioo (f p) (f q) :=
      hEq.symm ▸ ⟨hl₀.trans hs.1, hs.2.trans hu₀⟩
    exact ⟨hIn, ht.trans ((hγInv t hVal).2.symm.trans (congrArg γ hEq))⟩
  obtain ⟨r, U, T, hr, hU, hKU, hTS, hT, hTi, hTΓ, hTH, hTube₀, hTube₁, A, hA, hGerm⟩ :=
    exists_separable_tube_along_compact_orbit hZdim hNZ f p q hpm hmq γ Γ hΓ hΓCore
      c₀ c₁ hc₀ hci₀ hc₁ hci₁ hpSource hqSource hp₀ hq₀ L₀ L₁ hEnd₀ hEnd₁ hSplit₀ hSplit₁ hReg
  let L := ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr A).trans L₁
  have hL (t : ℝ) (z : Z) : L (t, z) = L₁ (t, A z) := rfl
  refine ⟨r, U, T, hr, hU, hKU, hTS, hT, hTi, hTΓ, hTH, hTube₀, hTube₁, L, ?_, ?_, hGerm⟩
  · intro t
    rw [hL, map_zero]
    exact (hAxis t).2
  · intro t z
    rw [hL, (hSplit t (A z)).2, hA]


set_option maxHeartbeats 8500000 in
set_option maxRecDepth 1500 in
/-- An actual connecting gradient orbit between adjacent
Morse indices has one separable height chart including
both critical endpoints. Its regular center is the
original orbit. -/
theorem exists_separable_tube_of_connecting_gradient_orbit
    (f : M → ℝ) (hf : ContMDiff (Model (I → ℝ)) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model (I → ℝ)) y)
    (hW : ContMDiff (Model (I → ℝ)) ((Model (I → ℝ)).prod (Model (I → ℝ))) ∞
      (fun y => TotalSpace.mk' (I → ℝ) y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model (I → ℝ)).prod R) (Model (I → ℝ)) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model (I → ℝ)) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model (I → ℝ)) R f y (W y))
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    {p q : M} {m : ℝ} (hpm : f p < m) (hmq : m < f q)
    (x : {y : M // f y = m})
    (hPos : ∀ y, f y ∈ Ioo (f p) (f q) → (0 : ℝ) < mfderiv (Model (I → ℝ)) R f y (W y))
    (hP : Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p))
    (hQ : Tendsto (fun t => Φ (x.val, t)) atTop (𝓝 q))
    {d : ℕ} (B : RegularLevelAtlas (I := I) f m d) (hd : 1 < d)
    (hDim : finrank ℝ E + finrank ℝ V = d + 1)
    (hIndex : finrank ℝ E' = finrank ℝ E + 1) (hCoindex : finrank ℝ V = finrank ℝ V' + 1)
    (c₀ : OpenPartialHomeomorph M (E × V)) (c₁ : OpenPartialHomeomorph M (E' × V'))
    (hc₀ : ContMDiffOn (Model (I → ℝ)) (Model (E × V)) ∞ c₀ c₀.source)
    (hci₀ : ContMDiffOn (Model (E × V)) (Model (I → ℝ)) ∞ c₀.symm c₀.target)
    (hc₁ : ContMDiffOn (Model (I → ℝ)) (Model (E' × V')) ∞ c₁ c₁.source)
    (hci₁ : ContMDiffOn (Model (E' × V')) (Model (I → ℝ)) ∞ c₁.symm c₁.target)
    (hp₀ : c₀ p = 0) (hq₀ : c₁ q = 0)
    (hHeight₀ : ∀ y ∈ c₀.source, f y = f p + quadraticMorseFunction (c₀ y))
    (hHeight₁ : ∀ y ∈ c₁.source, f y = f q + quadraticMorseFunction (c₁ y))
    {U₀ U₁ : Set M} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hpU : p ∈ U₀) (hqU : q ∈ U₁)
    (hSub₀ : U₀ ⊆ c₀.source) (hSub₁ : U₁ ⊆ c₁.source)
    (hMatch₀ : ∀ y ∈ U₀, W y = morseChartGradientField c₀ y)
    (hMatch₁ : ∀ y ∈ U₁, W y = morseChartGradientField c₁ y) :
    ∃ (v : V) (_ : ‖v‖ = 1) (r : ℝ) (U : Set ℝ)
      (T : OpenPartialHomeomorph (ℝ × (E × OrthogonalTo v)) M),
      0 < r ∧ IsOpen U ∧ Icc 0 1 ⊆ U ∧ T.source = U ×ˢ ball 0 r ∧
      ContMDiffOn (Model (ℝ × (E × OrthogonalTo v))) (Model (I → ℝ)) ∞ T T.source ∧
      ContMDiffOn (Model (I → ℝ)) (Model (ℝ × (E × OrthogonalTo v))) ∞ T.symm T.target ∧
      T (0, 0) = p ∧ T (1, 0) = q ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∃ t, T (s, 0) = Φ (x.val, t)) ∧
      ∀ z ∈ T.source,
        f (T z) = connectingOrbitCompactHeight (f p) (f q) z.1 + quadraticMorseFunction z.2 := by
  have hX : f x.val ∈ Ioo (f p) (f q) := x.property.symm ▸ ⟨hpm, hmq⟩
  obtain ⟨Γ, v, w, hv, hw, hΓ, _, hΓ₀, hΓ₁, hΓH, hΓOrbit, hΓEnd₀, hΓEnd₁⟩ :=
    exists_compact_connecting_gradient_orbit f hf W hW Φ hΦ hZero hFlow hAdd hNonneg hX
      hPos hP hQ c₀ c₁ hci₀ hci₁ hp₀ hq₀ hHeight₀ hHeight₁ hU₀ hU₁ hpU hqU hSub₀ hSub₁ hMatch₀ hMatch₁
  obtain ⟨r, U, T, hr, hU, hKU, hTS, hT, hTi, hTΓ, hTH, _, _, _⟩ :=
    exists_separable_tube_of_connecting_gradient_arc f hf W hW Φ hΦ hZero hFlow hAdd hNonneg (hCompact (f p) (f q))
      hpm hmq x hPos hP hQ B hd hDim hIndex hCoindex c₀ c₁ hc₀ hci₀ hc₁ hci₁ hp₀ hq₀
      hHeight₀ hHeight₁ (hSub₀ hpU) (hSub₁ hqU) v hv w hw Γ hΓ hΓH hΓOrbit hΓEnd₀ hΓEnd₁
  refine ⟨v, hv, r, U, T, hr, hU, hKU, hTS, hT, hTi, ?_, ?_, ?_, hTH⟩
  · exact (hTΓ 0 ⟨le_rfl, zero_le_one⟩).trans hΓ₀
  · exact (hTΓ 1 ⟨zero_le_one, le_rfl⟩).trans hΓ₁
  · intro s hs
    rw [hTΓ s (Ioo_subset_Icc_self hs)]
    exact hΓOrbit s hs

end

end Uniruledness.AbelianCover
