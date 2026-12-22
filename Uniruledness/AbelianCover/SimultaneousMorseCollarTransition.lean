import Uniruledness.AbelianCover.MorseCollarTransition
import Uniruledness.AbelianCover.DisjointMorseRadiusCutoff

/-! A single exterior flow matches the exact radial collars of
several disjoint critical charts at the same height. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {ι E F H M : Type*} [Finite ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- In a band with all critical points covered by disjoint Morse charts,
the common exterior moves diffeomorphically between regular levels.
The flow has the exact sphere-exchange coordinates on every collar. -/
theorem exists_simultaneous_morseCollar_ambientDiffeomorph (f : M → ℝ)
    (hf : ContMDiff (Model E) (Model ℝ) ∞ f) {c : ℝ}
    (e : ι → OpenPartialHomeomorph M (F × H))
    (hDisj : Pairwise fun i j => Disjoint (e i).source (e j).source)
    (he : ∀ i, ContMDiffOn (Model E) (Model (F × H)) ∞ (e i) (e i).source)
    (hei : ∀ i, ContMDiffOn (Model (F × H)) (Model E) ∞ (e i).symm (e i).target)
    (hHeight : ∀ i, ∀ x ∈ (e i).source, f x = c + quadraticMorseFunction (e i x))
    {l u a b r R εInner εOuter Rmax : ℝ}
    (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) (hr : 0 < r) (hεInner : 0 < εInner) (hεOuter : 0 < εOuter)
    (hR : R + εOuter < Rmax) (hMax : Rmax < r ^ 2)
    (hChart : ∀ i, ball (0 : F × H) r ⊆ (e i).target)
    (hSafe : ∀ h ∈ Icc l u, |h - c| < R - εInner)
    (hComp : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → (∀ i, x ≠ (e i).symm 0) →
      mfderiv (Model E) (Model ℝ) f x ≠ 0) :
    ∃ ρ : M → ℝ, ContMDiff (Model E) (Model ℝ) ∞ ρ ∧
      (∀ i x, x ∈ (e i).source → quadraticMorseSquaredRadius (e i x) ≤ Rmax →
        ρ x = quadraticMorseSquaredRadius (e i x)) ∧
      (∀ x, ρ x < Rmax → ∃ i, x ∈ (e i).source ∧ ρ x = quadraticMorseSquaredRadius (e i x)) ∧
      ∃ D : M ≃ₘ^∞⟮Model E, Model E⟯ M,
        (∀ x, f x = a ∧ R < ρ x ↔ f (D x) = b ∧ R < ρ (D x)) ∧
        ∀ i, ∀ R' ∈ Ioo (R - εInner) (R + εOuter), ∀ (p : sphere (0 : F) 1) (q : sphere (0 : H) 1),
          D ((e i).symm (quadraticMorseCollarPath R' p q (a - c))) =
            (e i).symm (quadraticMorseCollarPath R' p q (b - c)) := by
  classical
  obtain ⟨ρ, hρ, hExact, hInside, hInsideSame⟩ :=
    exists_smoothMorseRadiusCutoff_of_disjoint_charts e he hDisj hr hMax hChart
  let K := (f ⁻¹' Icc l u) ∩ {x | R - εInner ≤ ρ x}
  let A := K ∩ {x | ρ x ≤ R + εOuter}
  let U₀ (i : ι) := (e i).source ∩ e i ⁻¹' quadraticMorseNonzeroDirections F H
  let U := ⋃ i, U₀ i
  have hOpen₀ (i : ι) : IsOpen (U₀ i) :=
    (e i).isOpen_inter_preimage (quadraticMorseNonzeroDirections F H).isOpen
  have hLo : 0 < R - εInner := (abs_nonneg _).trans_lt (hSafe a (Ioo_subset_Icc_self ha))
  have hR₀ : 0 ≤ Rmax := by linarith
  have hZeroT (i : ι) : (0 : F × H) ∈ (e i).target := hChart i (mem_ball_self hr)
  have hZeroρ (i : ι) : ρ ((e i).symm 0) = 0 := by
    rw [hExact i _ ((e i).map_target (hZeroT i))]
    · simp [(e i).right_inv (hZeroT i), quadraticMorseSquaredRadius]
    · simpa [(e i).right_inv (hZeroT i), quadraticMorseSquaredRadius] using hR₀
  have hK : IsCompact K := hComp.inter_right (isClosed_le continuous_const hρ.continuous)
  have hA : IsClosed A := hK.isClosed.inter (isClosed_le hρ.continuous continuous_const)
  have hAU : A ⊆ U := by
    intro x hx
    obtain ⟨hH, hLoX, hHiX⟩ : f x ∈ Icc l u ∧ R - εInner ≤ ρ x ∧ ρ x ≤ R + εOuter :=
      ⟨hx.1.1, hx.1.2, hx.2⟩
    obtain ⟨i, hxE, hRho⟩ := hInside x (hHiX.trans_lt hR)
    have hn : f x - c = quadraticMorseFunction (e i x) := by rw [hHeight i x hxE]; ring
    have hZ : |quadraticMorseFunction (e i x)| < quadraticMorseSquaredRadius (e i x) := by
      rw [← hn, ← hRho]
      exact (hSafe (f x) hH).trans_le hLoX
    exact mem_iUnion.mpr ⟨i, hxE, mem_nonzeroDirections_of_height_lt_radius _ hZ⟩
  choose W₀ hW₀ hUnit₀ hRad₀ hLift using fun i => exists_morseChart_tangentHeightLift f hf c
    (e i) (he i) (hei i) (hHeight i)
  let W₁ (x : M) : TangentSpace (Model E) x :=
    if h : ∃ i, x ∈ U₀ i then W₀ h.choose x else 0
  have hChoose (x : M) (i : ι) (hx : x ∈ U₀ i) : W₁ x = W₀ i x := by
    have hex : ∃ i, x ∈ U₀ i := ⟨i, hx⟩
    have heq : hex.choose = i := by
      by_contra h
      have hx' : x ∈ U₀ hex.choose := hex.choose_spec
      exact Set.disjoint_left.mp (hDisj h) hx'.1 hx.1
    change (if h : ∃ j, x ∈ U₀ j then W₀ h.choose x else 0) = W₀ i x
    rw [dif_pos hex, heq]
  have hW₁ : ContMDiffOn (Model E) ((Model E).prod (Model E)) ∞
      (fun y => TotalSpace.mk' E y (W₁ y)) U := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    apply ContMDiffAt.contMDiffWithinAt
    apply ((hW₀ i x hi).contMDiffAt ((hOpen₀ i).mem_nhds hi)).congr_of_eventuallyEq
    filter_upwards [(hOpen₀ i).eventually_mem hi] with y hy
    rw [hChoose y i hy]
  obtain ⟨C, W, hC, hOff, hW, hUnit, hMatch⟩ :=
    exists_compactlySupported_unitHeightVectorField_matching f hf hK hA inter_subset_left
      (isOpen_iUnion hOpen₀) hAU
      (fun x hx => hRegular x hx.1 (fun i hz => hLo.not_ge (by simpa [hz, hZeroρ i] using hx.2)))
      W₁ hW₁ (fun x hx => by
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx.1
        rw [hChoose x i hi]
        exact hUnit₀ i x hi)
  obtain ⟨Φ, hΦ, hZero, hFlow, hAdd⟩ := exists_smooth_manifoldFlow_of_compact_support W hW hC hOff
  have hRad (x : M) (hx : f x ∈ Ioo l u) (hRho : ρ x ∈ Ioo (R - εInner) (R + εOuter)) :
      mfderiv (Model E) (Model ℝ) ρ x (W x) = (0 : ℝ) := by
    have hAx : x ∈ A := ⟨⟨Ioo_subset_Icc_self hx, hRho.1.le⟩, hRho.2.le⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hAU hAx)
    have hNear : ∀ᶠ y in 𝓝 x, ρ y < Rmax :=
      hρ.continuous.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (hRho.2.trans hR))
    have hEq : ρ =ᶠ[𝓝 x] quadraticMorseSquaredRadius ∘ e i := by
      filter_upwards [hNear, (e i).open_source.eventually_mem hi.1] with y hy hY
      exact hInsideSame i y hY hy
    rw [hMatch x hAx, hChoose x i hi, hEq.mfderiv_eq]
    exact hRad₀ i x hi
  let D : M ≃ₘ^∞⟮Model E, Model E⟯ M :=
    { toFun := fun x => Φ (x, b - a)
      invFun := fun y => Φ (y, a - b)
      left_inv := fun x => by
        change Φ (Φ (x, b - a), a - b) = x
        rw [← hAdd, show b - a + (a - b) = 0 by ring, hZero]
      right_inv := fun y => by
        change Φ (Φ (y, a - b), b - a) = y
        rw [← hAdd, show a - b + (b - a) = 0 by ring, hZero]
      contMDiff_toFun := hΦ.comp (contMDiff_id.prodMk contMDiff_const)
      contMDiff_invFun := hΦ.comp (contMDiff_id.prodMk contMDiff_const) }
  let ε := min εInner εOuter
  have hε : 0 < ε := lt_min hεInner hεOuter
  have hSmaller : Ioo (R - ε) (R + ε) ⊆ Ioo (R - εInner) (R + εOuter) :=
    Ioo_subset_Ioo (sub_le_sub_left (min_le_left _ _) _) (by
      have h : ε ≤ εOuter := min_le_right _ _
      linarith)
  refine ⟨ρ, hρ, hExact, hInside, D,
    exteriorLevels_iff_of_heightFlow f ρ hf hρ W Φ hΦ hZero hFlow hAdd ha hb hε
      (fun x hx hxR => hUnit x ⟨Ioo_subset_Icc_self hx, (sub_le_self R hεInner.le).trans hxR⟩)
      (fun x hx hRx => hRad x hx (hSmaller hRx)), ?_⟩
  intro i R' hR' p q
  let γ (t : ℝ) := (e i).symm (quadraticMorseCollarPath R' p q (a - c + t))
  have hγ : IsMIntegralCurveOn (I := Model E) γ W (Ioo (l - a) (u - a)) := by
    apply morseCollarPath_isMIntegralCurveOn (e i) (hei i) W
    intro t ht z
    have hht : a + t ∈ Icc l u := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hz := (hSafe (a + t) hht).trans hR'.1
    rw [show a + t - c = a - c + t by ring] at hz
    obtain ⟨_, hZHeight, hZRadius⟩ := quadraticMorseCollarPath_height_radius R' p q hz
    have hTZ : z ∈ (e i).target := hChart i (quadraticMorseClosedRadius_subset_ball hr hMax
      (show quadraticMorseSquaredRadius z ≤ Rmax from hZRadius.trans_le (hR'.2.trans hR).le))
    have hRS : ρ ((e i).symm z) = R' := by
      rw [hExact i _ ((e i).map_target hTZ), (e i).right_inv hTZ, hZRadius]
      rw [(e i).right_inv hTZ, hZRadius]
      exact (hR'.2.trans hR).le
    have hFS : f ((e i).symm z) = a + t := by
      rw [hHeight i _ ((e i).map_target hTZ), (e i).right_inv hTZ, hZHeight]
      ring
    have hAX : (e i).symm z ∈ A := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change f ((e i).symm z) ∈ Icc l u
        rwa [hFS]
      · change R - εInner ≤ ρ ((e i).symm z)
        rw [hRS]
        exact hR'.1.le
      · change ρ ((e i).symm z) ≤ R + εOuter
        rw [hRS]
        exact hR'.2.le
    have hUi : (e i).symm z ∈ U₀ i := by
      refine ⟨(e i).map_target hTZ, ?_⟩
      change e i ((e i).symm z) ∈ quadraticMorseNonzeroDirections F H
      rw [(e i).right_inv hTZ]
      apply mem_nonzeroDirections_of_height_lt_radius
      rwa [hZHeight, hZRadius]
    refine ⟨hz, hTZ, ?_⟩
    rw [hMatch _ hAX, hChoose _ i hUi, hLift i _ hUi, (e i).right_inv hTZ]
  have h₀ : (0 : ℝ) ∈ Ioo (l - a) (u - a) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hEnd : b - a ∈ Ioo (l - a) (u - a) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hEq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h₀
    (hW.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    ((hFlow (γ 0)).isMIntegralCurveOn _) hγ (hZero (γ 0)) hEnd
  change Φ (γ 0, b - a) = γ (b - a) at hEq
  change Φ ((e i).symm (quadraticMorseCollarPath R' p q (a - c)), b - a) = _
  simpa only [γ, add_zero, show a - c + (b - a) = b - c by ring] using hEq

end

end Uniruledness.AbelianCover
