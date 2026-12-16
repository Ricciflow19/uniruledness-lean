import Uniruledness.AbelianCover.FiniteMorseBandPSC

/-! Propagate positive scalar curvature across a compact band without
choosing a sequence of intermediate levels in advance. -/

namespace Uniruledness.AbelianCover

open Function Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev Model (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)

private def criticalValuesIn (f : M → ℝ) (s : Set ℝ) : Set ℝ :=
  f '' {p | f p ∈ s ∧ mfderiv (Model (I → ℝ)) (Model ℝ) f p = 0}

/-- A Morse chart at a critical point with positive descending
dimension and ascending dimension at least three. -/
def HasPSCMorseChart (f : M → ℝ) (p : M) (d : ℕ) : Prop :=
  ∃ (k j : ℕ) (e : OpenPartialHomeomorph M (Euc k × Euc j)),
    0 < k ∧ 3 ≤ j ∧ k + j = d + 1 ∧ p ∈ e.source ∧ e p = 0 ∧
    ContMDiffOn (Model (I → ℝ)) (Model (Euc k × Euc j)) ∞ e e.source ∧
    ContMDiffOn (Model (Euc k × Euc j)) (Model (I → ℝ)) ∞ e.symm e.target ∧
    ∀ x ∈ e.source, f x = f p + quadraticMorseFunction (e x)

private theorem mfderiv_ne_zero_of_chartExpression
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M → ℝ} (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f)
    (e : OpenPartialHomeomorph M E)
    (hei : ContMDiffOn (Model E) (Model (I → ℝ)) ∞ e.symm e.target)
    (g : E → ℝ) (hEq : ∀ x ∈ e.source, f x = g (e x))
    {x : M} (hx : x ∈ e.source) (hD : fderiv ℝ g (e x) ≠ 0) :
    mfderiv (Model (I → ℝ)) (Model ℝ) f x ≠ 0 := by
  have hxT := e.map_source hx
  have hG : f ∘ e.symm =ᶠ[𝓝 (e x)] g := (e.open_target.eventually_mem hxT).mono fun z hz =>
    (hEq _ (e.map_target hz)).trans (congrArg g (e.right_inv hz))
  have hEi := (hei.contMDiffAt (e.open_target.mem_nhds hxT)).mdifferentiableAt (by simp)
  have hf' := (hf (e.symm (e x))).mdifferentiableAt (by simp)
  intro hZero
  apply hD
  have hFM : fderiv ℝ (f ∘ e.symm) (e x) = mfderiv (Model E) (Model ℝ) (f ∘ e.symm) (e x) :=
    (mfderiv_eq_fderiv (f := f ∘ e.symm) (x := e x)).symm
  rw [← hG.fderiv_eq, hFM, mfderiv_comp _ hf' hEi]
  change (mfderiv (Model (I → ℝ)) (Model ℝ) f (e.symm (e x)) : (I → ℝ) →L[ℝ] ℝ).comp
    (mfderiv (Model E) (Model (I → ℝ)) e.symm (e x) : E →L[ℝ] (I → ℝ)) = 0
  have hZero' : (mfderiv (Model (I → ℝ)) (Model ℝ) f (e.symm (e x)) : (I → ℝ) →L[ℝ] ℝ) = 0 := by
    rw [e.left_inv hx]
    exact hZero
  rw [hZero']
  rfl

/-- In a quadratic Morse chart, the center is the only critical
point, irrespective of the signature. -/
theorem exists_isolatingOpen_of_quadraticMorseChart
    {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : M → ℝ} {p : M} (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f)
    (e : OpenPartialHomeomorph M (E × V)) (hp : p ∈ e.source) (hp₀ : e p = 0)
    (hei : ContMDiffOn (Model (E × V)) (Model (I → ℝ)) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, f x = f p + quadraticMorseFunction (e x)) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, mfderiv (Model (I → ℝ)) (Model ℝ) f x = 0 → x = p := by
  refine ⟨e.source, e.open_source, hp, fun x hx hD => ?_⟩
  have hX : e x = 0 := by
    by_contra hNZ
    have hNZ' : fderiv ℝ (fun z => f p + quadraticMorseFunction z) (e x) ≠ 0 := by
      rw [fderiv_const_add]
      exact quadraticMorseFunction_fderiv_ne_zero _ hNZ
    exact mfderiv_ne_zero_of_chartExpression hf e hei _ hHeight hx hNZ' hD
  exact e.injOn hx hp (hX.trans hp₀.symm)

/-- Each admissible Morse chart contains at most one critical point,
its center. -/
theorem HasPSCMorseChart.exists_isolatingOpen {f : M → ℝ} {p : M} {d : ℕ}
    (h : HasPSCMorseChart (I := I) f p d)
    (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, mfderiv (Model (I → ℝ)) (Model ℝ) f x = 0 → x = p := by
  obtain ⟨_, _, e, _, _, _, hp, hZero, _, hei, hHeight⟩ := h
  exact exists_isolatingOpen_of_quadraticMorseChart hf e hp hZero hei hHeight

/-- The regular points of a smooth height have neighborhoods of
regular points. -/
theorem exists_regularHeight_open {f : M → ℝ} (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f)
    {d : ℕ} (hDim : Fintype.card I = d + 1) {p : M}
    (hp : mfderiv (Model (I → ℝ)) (Model ℝ) f p ≠ 0) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, mfderiv (Model (I → ℝ)) (Model ℝ) f x ≠ 0 := by
  obtain ⟨e, hpE, _, _, hei, hHeight⟩ := exists_manifoldRegularHeightChart f p hf hp hDim
  refine ⟨e.source, e.open_source, hpE, fun x hx => ?_⟩
  apply mfderiv_ne_zero_of_chartExpression hf e hei Prod.fst (fun y hy => (hHeight y hy).symm) hx
  intro hZero
  rw [fderiv_fst] at hZero
  have h := congrArg (fun L : (ℝ × (Fin d → ℝ)) →L[ℝ] ℝ => L (1, 0)) hZero
  change (1 : ℝ) = 0 at h
  exact one_ne_zero h

/-- A compact band whose critical points have Morse charts contains
only finitely many critical points. -/
theorem finite_criticalPointsIn_compactMorseBand (f : M → ℝ)
    (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f)
    {d : ℕ} (hDim : Fintype.card I = d + 1) {s : Set ℝ} (hK : IsCompact (f ⁻¹' s))
    (hMorse : ∀ p, f p ∈ s → mfderiv (Model (I → ℝ)) (Model ℝ) f p = 0 →
      HasPSCMorseChart (I := I) f p d) :
    {p | f p ∈ s ∧ mfderiv (Model (I → ℝ)) (Model ℝ) f p = 0}.Finite := by
  classical
  let K := f ⁻¹' s
  have hOpen (p : K) : ∃ U : Set M, IsOpen U ∧ p.1 ∈ U ∧
      ∀ x ∈ U, mfderiv (Model (I → ℝ)) (Model ℝ) f x = 0 → x = p.1 := by
    by_cases hp : mfderiv (Model (I → ℝ)) (Model ℝ) f p.1 = 0
    · exact (hMorse p.1 p.2 hp).exists_isolatingOpen hf
    · obtain ⟨U, hU, hpU, hReg⟩ := exists_regularHeight_open hf hDim hp
      exact ⟨U, hU, hpU, fun x hx h => (hReg x hx h).elim⟩
  choose U hU hIn hUnique using hOpen
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hIn ⟨x, hx⟩⟩
  refine (t.finite_toSet.image (Subtype.val : K → M)).subset ?_
  intro x hx
  obtain ⟨p, hp, hxU⟩ := mem_iUnion₂.mp (ht hx.1)
  exact ⟨p, hp, (hUnique p x hxU hx.2).symm⟩

private theorem exists_thickening_disjoint_of_isClosed {C : Set ℝ} (hC : IsClosed C)
    {l u a b : ℝ} (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) (hab : a ≤ b)
    (hNone : ∀ x ∈ Icc a b, x ∉ C) :
    ∃ l' u', l ≤ l' ∧ u' ≤ u ∧ a ∈ Ioo l' u' ∧ b ∈ Ioo l' u' ∧
      ∀ x ∈ Icc l' u', x ∉ C := by
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hC.isOpen_compl a (hNone a ⟨le_rfl, hab⟩)
  obtain ⟨s, hs, hBall'⟩ := Metric.isOpen_iff.mp hC.isOpen_compl b (hNone b ⟨hab, le_rfl⟩)
  let l' := max l (a - r / 2)
  let u' := min u (b + s / 2)
  have hl' : l' < a := max_lt ha.1 (by linarith)
  have hu' : b < u' := lt_min hb.2 (by linarith)
  refine ⟨l', u', le_max_left _ _, min_le_left _ _, ⟨hl', hab.trans_lt hu'⟩, ⟨hl'.trans_le hab, hu'⟩, ?_⟩
  intro x hx
  by_cases hxa : x < a
  · apply hBall
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hxa)]
    have h := (le_max_right l (a - r / 2)).trans hx.1
    linarith
  · by_cases hxb : b < x
    · apply hBall'
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxb)]
      have h := hx.2.trans (min_le_right u (b + s / 2))
      linarith
    · exact hNone x ⟨le_of_not_gt hxa, le_of_not_gt hxb⟩

private theorem exists_isolated_symmetric_band {C : Set ℝ} (hC : C.Finite) {a b c r : ℝ}
    (hac : a < c) (hcb : c < b) (hr : 0 < r) :
    ∃ (t δ : ℝ), 0 < t ∧ 0 < δ ∧ a < c - t - δ ∧ c + t + δ < b ∧ t + δ < r ∧
      ∀ z ∈ Icc (c - t - δ) (c + t + δ), z ∈ C → z = c := by
  have hClosed : IsClosed (C \ {c}) := (hC.subset sdiff_subset).isClosed
  have hc : c ∈ (C \ {c})ᶜ := fun h => h.2 (mem_singleton c)
  obtain ⟨s, hs, hB⟩ := Metric.isOpen_iff.mp hClosed.isOpen_compl c hc
  let w := min (min (c - a) (b - c)) (min r s) / 4
  have hw : 0 < w := by dsimp [w]; positivity
  have hwa : 4 * w ≤ c - a := by
    have h := (min_le_left (min (c - a) (b - c)) (min r s)).trans (min_le_left _ _)
    dsimp [w]; linarith
  have hwb : 4 * w ≤ b - c := by
    have h := (min_le_left (min (c - a) (b - c)) (min r s)).trans (min_le_right _ _)
    dsimp [w]; linarith
  have hwr : 4 * w ≤ r := by
    have h := (min_le_right (min (c - a) (b - c)) (min r s)).trans (min_le_left _ _)
    dsimp [w]; linarith
  have hws : 4 * w ≤ s := by
    have h := (min_le_right (min (c - a) (b - c)) (min r s)).trans (min_le_right _ _)
    dsimp [w]; linarith
  refine ⟨w, w, hw, hw, by linarith, by linarith, by linarith, ?_⟩
  intro z hz hCz
  have hzBall : z ∈ ball c s := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  by_contra hNe
  exact hB hzBall ⟨hCz, hNe⟩

set_option maxHeartbeats 9500000 in
/-- Propagate PSC through a compact band whenever every
critical point has a local PSC crossing. The intervening
levels are chosen around the distinct critical heights. -/
theorem psc_of_compact_morseBand_of_isolated_crossings
    (f : M → ℝ) (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f)
    {d : ℕ} (hDim : Fintype.card I = d + 1) {l u a b : ℝ}
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hDistinct : InjOn f {p | f p ∈ Icc l u ∧ mfderiv (Model (I → ℝ)) (Model ℝ) f p = 0})
    (hFinite : {p | f p ∈ Icc l u ∧ mfderiv (Model (I → ℝ)) (Model ℝ) f p = 0}.Finite)
    (hCross : ∀ p, f p ∈ Icc l u → mfderiv (Model (I → ℝ)) (Model ℝ) f p = 0 →
      ∃ r > 0, ∀ {t l' u' : ℝ}, 0 < t → u' < f p + r →
      f p - t ∈ Ioo l' u' → f p + t ∈ Ioo l' u' →
      IsCompact (f ⁻¹' Icc l' u') →
      (∀ x, f x ∈ Icc l' u' → x ≠ p → mfderiv (Model (I → ℝ)) (Model ℝ) f x ≠ 0) →
      ∀ (A' : RegularLevelAtlas (I := I) f (f p - t) d)
        (B' : RegularLevelAtlas (I := I) f (f p + t) d),
        A'.HasPositiveScalarCurvature → B'.HasPositiveScalarCurvature)
    (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) (hab : a < b)
    (hRa : ∀ p, f p = a → mfderiv (Model (I → ℝ)) (Model ℝ) f p ≠ 0)
    (hRb : ∀ p, f p = b → mfderiv (Model (I → ℝ)) (Model ℝ) f p ≠ 0)
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d) :
    A.HasPositiveScalarCurvature → B.HasPositiveScalarCurvature := by
  let C := criticalValuesIn (I := I) f (Icc l u)
  have hC : C.Finite := hFinite.image f
  have hEx (p : M) (hp : f p ∈ Icc l u) (hDp : mfderiv (Model (I → ℝ)) (Model ℝ) f p = 0) : f p ∈ C :=
    ⟨p, ⟨hp, hDp⟩, rfl⟩
  have hRegOf (s : ℝ) (hs : s ∈ Icc l u) (hCNot : s ∉ C) (p : M) (hp : f p = s) :
      mfderiv (Model (I → ℝ)) (Model ℝ) f p ≠ 0 := fun h => hCNot (hp ▸ hEx p (hp.symm ▸ hs) h)
  let S (a b : ℝ) := C ∩ Icc a b
  have hSF (a b : ℝ) : (S a b).Finite := hC.subset inter_subset_left
  generalize hN : (S a b).ncard = N
  induction N using Nat.strong_induction_on generalizing a b with
  | ind N ih =>
    intro hPSC
    by_cases hSome : (S a b).Nonempty
    · obtain ⟨c, hcC, hc⟩ := hSome
      obtain ⟨p, ⟨hpRange, hpCrit⟩, hp⟩ := hcC
      subst c
      have hcC : f p ∈ C := hEx p hpRange hpCrit
      have hac : a < f p := lt_of_le_of_ne hc.1 (fun h => hRa p h.symm hpCrit)
      have hcb : f p < b := lt_of_le_of_ne hc.2 (fun h => hRb p h hpCrit)
      obtain ⟨r, hr, hStep⟩ := hCross p hpRange hpCrit
      obtain ⟨t, δ, ht, hδ, hLow, hHigh, hRoom, hIsolated⟩ :=
        exists_isolated_symmetric_band hC hac hcb hr
      let a' := f p - t
      let b' := f p + t
      have haa' : a < a' := by dsimp [a']; linarith
      have hb'b : b' < b := by dsimp [b']; linarith
      have ha'b' : a' < b' := by dsimp [a', b']; linarith
      have ha' : a' ∈ Ioo l u := ⟨ha.1.trans haa', (ha'b'.trans hb'b).trans hb.2⟩
      have hb' : b' ∈ Ioo l u := ⟨ha'.1.trans ha'b', hb'b.trans hb.2⟩
      let l' := a' - δ
      let u' := b' + δ
      have hBandIn : Icc l' u' ⊆ Icc l u :=
        Icc_subset_Icc (ha.1.trans hLow).le (hHigh.trans hb.2).le
      have hK' := hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) (preimage_mono hBandIn)
      have ha'M : a' ∈ Ioo l' u' := ⟨by dsimp [l']; linarith, by dsimp [u']; linarith⟩
      have hb'M : b' ∈ Ioo l' u' := ⟨by dsimp [l']; linarith, by dsimp [u']; linarith⟩
      have ha'Not : a' ∉ C := fun h =>
        (show a' ≠ f p by dsimp [a']; linarith) (hIsolated _ (Ioo_subset_Icc_self ha'M) h)
      have hb'Not : b' ∉ C := fun h =>
        (show b' ≠ f p by dsimp [b']; linarith) (hIsolated _ (Ioo_subset_Icc_self hb'M) h)
      have ha'R := hRegOf a' (Ioo_subset_Icc_self ha') ha'Not
      have hb'R := hRegOf b' (Ioo_subset_Icc_self hb') hb'Not
      obtain ⟨A'⟩ := exists_regularLevelAtlas f a' d hDim hf ha'R
      obtain ⟨B'⟩ := exists_regularLevelAtlas f b' d hDim hf hb'R
      have hlSub : S a a' ⊂ S a b := by
        apply (Set.ssubset_iff_of_subset (inter_subset_inter_right _ (Icc_subset_Icc_right (ha'b'.trans hb'b).le))).mpr
        exact ⟨f p, ⟨hcC, hc⟩, fun h => (show a' < f p by dsimp [a']; linarith).not_ge h.2.2⟩
      have hrSub : S b' b ⊂ S a b := by
        apply (Set.ssubset_iff_of_subset (inter_subset_inter_right _ (Icc_subset_Icc_left (haa'.trans ha'b').le))).mpr
        exact ⟨f p, ⟨hcC, hc⟩, fun h => (show f p < b' by dsimp [b']; linarith).not_ge h.2.1⟩
      have hLeft := ih _ ((Set.ncard_lt_ncard hlSub (hSF a b)).trans_eq hN)
        ha ha' haa' hRa ha'R A A' rfl hPSC
      have hOnly (x : M) (hx : f x ∈ Icc l' u') (hNe : x ≠ p) :
          mfderiv (Model (I → ℝ)) (Model ℝ) f x ≠ 0 := by
        intro hZero
        have hMem := hEx x (hBandIn hx) hZero
        have hSame := hIsolated (f x) hx hMem
        exact hNe (hDistinct ⟨hBandIn hx, hZero⟩ ⟨hpRange, hpCrit⟩ hSame)
      have hU' : u' < f p + r := by dsimp [u', b']; linarith
      have hMiddle := hStep ht hU' ha'M hb'M hK' hOnly A' B' hLeft
      exact ih _ ((Set.ncard_lt_ncard hrSub (hSF a b)).trans_eq hN)
        hb' hb hb'b hb'R hRb B' B rfl hMiddle
    · have hNone (x : ℝ) (hx : x ∈ Icc a b) : x ∉ C := fun h => hSome ⟨x, h, hx⟩
      obtain ⟨l', u', hl, hu, ha', hb', hRegular⟩ :=
        exists_thickening_disjoint_of_isClosed hC.isClosed ha hb hab.le hNone
      have hSub : Icc l' u' ⊆ Icc l u := Icc_subset_Icc hl hu
      exact RegularLevelAtlas.psc_of_regularBand hf ha' hb'
        (hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) (preimage_mono hSub))
        (fun x hx hZero => hRegular _ hx (hEx x (hSub hx) hZero)) A B hPSC

/-- An admissible saddle chart yields the local crossings
needed by compact-band PSC propagation. -/
theorem HasPSCMorseChart.exists_isolated_psc_crossings {f : M → ℝ}
    (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f) {p : M} {d : ℕ}
    (hMorse : HasPSCMorseChart (I := I) f p d) :
    ∃ r > 0, ∀ {t l u : ℝ}, 0 < t → u < f p + r →
      f p - t ∈ Ioo l u → f p + t ∈ Ioo l u →
      IsCompact (f ⁻¹' Icc l u) →
      (∀ x, f x ∈ Icc l u → x ≠ p → mfderiv (Model (I → ℝ)) (Model ℝ) f x ≠ 0) →
      ∀ (A : RegularLevelAtlas (I := I) f (f p - t) d)
        (B : RegularLevelAtlas (I := I) f (f p + t) d),
        A.HasPositiveScalarCurvature → B.HasPositiveScalarCurvature := by
  obtain ⟨k, j, e, hk, hj, hRank, hpE, hE₀, he, hei, hHeight⟩ := hMorse
  have hEPoint : (0 : Euc k × Euc j) ∈ e.target := hE₀ ▸ e.map_source hpE
  have hCritPoint : e.symm 0 = p := (congrArg e.symm hE₀).symm.trans (e.left_inv hpE)
  obtain ⟨r, hr, hChart⟩ := Metric.isOpen_iff.mp e.open_target 0 hEPoint
  refine ⟨r ^ 2, sq_pos_of_pos hr, ?_⟩
  intro t l' u' ht hU' ha' hb' hK' hOnly A' B' hPSC
  have hRoom : t < r ^ 2 := by linarith [hb'.2]
  exact RegularLevelAtlas.psc_of_morseBand hf A' B'
    (by simpa only [finrank_euclideanSpace_fin] using hk)
    (by simpa only [finrank_euclideanSpace_fin] using hj)
    (by simpa only [finrank_euclideanSpace_fin] using hRank)
    e he hei hHeight ha' hb' ht hr hRoom hChart hK'
    (fun x hx hNe => hOnly x hx (fun h => hNe (h.trans hCritPoint.symm))) hPSC

/-- On a compact height band with finitely many isolated critical
values and admissible saddle charts, PSC transfers between any two
regular levels in increasing order. The intervening levels are
chosen within the proof. -/
theorem psc_of_compact_morseBand
    (f : M → ℝ) (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f)
    {d : ℕ} (hDim : Fintype.card I = d + 1) {l u a b : ℝ}
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hDistinct : InjOn f {p | f p ∈ Icc l u ∧ mfderiv (Model (I → ℝ)) (Model ℝ) f p = 0})
    (hMorse : ∀ p, f p ∈ Icc l u → mfderiv (Model (I → ℝ)) (Model ℝ) f p = 0 → HasPSCMorseChart (I := I) f p d)
    (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) (hab : a < b)
    (hRa : ∀ p, f p = a → mfderiv (Model (I → ℝ)) (Model ℝ) f p ≠ 0)
    (hRb : ∀ p, f p = b → mfderiv (Model (I → ℝ)) (Model ℝ) f p ≠ 0)
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d) :
    A.HasPositiveScalarCurvature → B.HasPositiveScalarCurvature := by
  apply psc_of_compact_morseBand_of_isolated_crossings f hf hDim hK hDistinct
    (finite_criticalPointsIn_compactMorseBand f hf hDim hK hMorse) ?_ ha hb hab hRa hRb A B
  exact fun p hp h => (hMorse p hp h).exists_isolated_psc_crossings hf

end

end Uniruledness.AbelianCover
