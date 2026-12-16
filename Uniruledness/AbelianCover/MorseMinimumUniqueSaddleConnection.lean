import Uniruledness.AbelianCover.ProperMorseIndexOneFlow
import Uniruledness.AbelianCover.MorseSaddleBranchSeparation
import Uniruledness.AbelianCover.MinimumMorseBandComponents
import Uniruledness.AbelianCover.IndexOrderedMorseBandCut

/-! A minimum in a connected zero-one Morse band
has a unique branch from some index-one point, once
connections among index-one points have been removed. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 17000000 in
set_option maxRecDepth 1800 in
/-- A minimum in an index-ordered connected band of zero-
and one-handles has a unique connection to some index-one
point at an intermediate regular section, provided the
gradient has no index-one to index-one connections. -/
theorem exists_unique_morse_connection_from_minimum_in_connected_zero_one_band
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J I) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J I) R f p = 0})
    {a b : ℝ} (hab : a < b) (hConn : IsPreconnected (f ⁻¹' Ioo a b))
    (hRa : ∀ x, f x = a → mfderiv (J I) R f x ≠ 0)
    (hRb : ∀ x, f x = b → mfderiv (J I) R f x ≠ 0)
    (hOrder : ∀ x y, mfderiv (J I) R f x = 0 → mfderiv (J I) R f y = 0 →
      f x < f y → morseCriticalIndex (I := I) f x ≤ morseCriticalIndex (I := I) f y)
    (hLow : ∀ x, mfderiv (J I) R f x = 0 → f x ∈ Icc a b → morseCriticalIndex (I := I) f x < 2)
    {D E : {p : M // mfderiv (J I) R f p = 0} → Type}
    [∀ p, NormedAddCommGroup (D p)] [∀ p, InnerProductSpace ℝ (D p)] [∀ p, FiniteDimensional ℝ (D p)]
    [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)]
    (c : ∀ p, OpenPartialHomeomorph M (D p × E p))
    (hCi : ∀ p, ContMDiffOn 𝓘(ℝ, D p × E p) (J I) ∞ (c p).symm (c p).target)
    (h₀ : ∀ p, c p p.val = 0)
    (hQ : ∀ p x, x ∈ (c p).source → f x = f p.val + quadraticMorseFunction (c p x))
    (hD : ∀ p, finrank ℝ (D p) = morseCriticalIndex (I := I) f p.val)
    (U : {p : M // mfderiv (J I) R f p = 0} → Set M)
    (hU : ∀ p, IsOpen (U p)) (hpU : ∀ p, p.val ∈ U p) (hUS : ∀ p, U p ⊆ (c p).source)
    (G : CompactGradientLikeFlow (D := I → ℝ) f)
    (hMatch : ∀ p x, x ∈ U p → G.field x = morseChartGradientField (c p) x)
    (hPos : ∀ x, f x ∈ Icc a b → mfderiv (J I) R f x ≠ 0 → (0 : ℝ) < mfderiv (J I) R f x (G.field x))
    (hNo : ∀ p q : {p : M // mfderiv (J I) R f p = 0}, f p.val ∈ Icc a b → f q.val ∈ Icc a b →
      f p.val < f q.val → morseCriticalIndex (I := I) f p.val = 1 → morseCriticalIndex (I := I) f q.val = 1 →
      ¬ G.connects p.val q.val)
    (p : {p : M // mfderiv (J I) R f p = 0}) (hp : f p.val ∈ Icc a b)
    (hpIndex : morseCriticalIndex (I := I) f p.val = 0)
    (hBelow : (f ⁻¹' Ioo a (f p.val)).Nonempty) :
    ∃ (q : {p : M // mfderiv (J I) R f p = 0}) (h : ℝ),
      f q.val ∈ Icc a b ∧ morseCriticalIndex (I := I) f q.val = 1 ∧ h ∈ Ioo (f p.val) (f q.val) ∧
      (∀ x, f x = h → (0 : ℝ) < mfderiv (J I) R f x (G.field x)) ∧
      ∃! x, f x = h ∧ Tendsto (fun t => G.flow (x, t)) atBot (𝓝 p.val) ∧
        Tendsto (fun t => G.flow (x, t)) atTop (𝓝 q.val) := by
  classical
  let Crit := {p : M // mfderiv (J I) R f p = 0}
  obtain ⟨l, hl, hRl, hCut⟩ :=
    exists_regular_cut_of_index_ordered_morse_band f hab hFinite hDistinct hRa hRb hOrder 1
  have hpl : f p.val < l := (hCut p.val p.property hp).1.mpr (by rw [hpIndex]; decide)
  have hpa : a < f p.val := hp.1.lt_of_ne (fun h => hRa p.val h.symm p.property)
  have hModel (q : Crit) (z : D q × E q) {s t : ℝ} (hStart : (0 : ℝ) ∈ Ioo s t)
      (hDom : ∀ w ∈ Ioo s t, quadraticMorseGradientFlow w z ∈ (c q).target ∧
        (c q).symm (quadraticMorseGradientFlow w z) ∈ U q) :
      ∀ w ∈ Ioo s t, G.flow ((c q).symm z, w) = (c q).symm (quadraticMorseGradientFlow w z) :=
    morseGradientFlow_eq_quadratic_in_chart_interval (c q) (hCi q) G.field G.smooth_field G.flow
      G.flow_zero G.integral_curve (hMatch q) z hStart hDom
  have hOpenMin (x : M) (hx : f x ∈ Icc a l) (hCrit : mfderiv (J I) R f x = 0) :
      IsOpen {y | Tendsto (fun t => G.flow (y, t)) atBot (𝓝 x)} := by
    let q : Crit := ⟨x, hCrit⟩
    have hxL : f x < l := hx.2.lt_of_ne (fun h => hRl x h hCrit)
    have hi := (hCut x hCrit ⟨hx.1, hx.2.trans hl.2.le⟩).1.mp hxL
    have hZero : finrank ℝ (D q) = 0 := by
      change morseCriticalIndex (I := I) f q.val < 1 at hi
      exact (hD q).trans (Nat.lt_one_iff.mp hi)
    let : Subsingleton (D q) := Module.finrank_zero_iff.mp hZero
    exact isOpen_backward_basin_of_morse_minimum (c q) (h₀ q) G.flow G.smooth_flow.continuous
      G.flow_zero G.flow_add (hU q) (hpU q) (hUS q) (hModel q)
  obtain ⟨hParts, _⟩ := backward_morse_band_partition_by_open_basins f hf G.field G.flow
    G.smooth_flow.continuous G.flow_zero G.integral_curve G.flow_add G.nonnegative_height
    (hCompact a l) hDistinct (fun x hx => hPos x ⟨hx.1, hx.2.trans hl.2.le⟩) hOpenMin
  let O : Opens M := ⟨f ⁻¹' Ioo a l, isOpen_Ioo.preimage hf.continuous⟩
  let K := f ⁻¹' Icc a l
  let j (x : O) : K := ⟨x.val, Ioo_subset_Icc_self x.property⟩
  let A₀ := backwardMorseBandPart f G.flow a l (some p.val)
  have hA₀ : IsClopen A₀ := hParts (some ⟨p.val, ⟨hpa.le, hpl.le⟩, p.property⟩)
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let A := Subtype.val '' (j ⁻¹' A₀)
  let B := Subtype.val '' (j ⁻¹' A₀ᶜ)
  have hA : IsOpen A := O.isOpenEmbedding'.isOpenMap _ (hA₀.isOpen.preimage hj)
  have hB : IsOpen B := O.isOpenEmbedding'.isOpenMap _ (hA₀.compl.isOpen.preimage hj)
  have hDis : Disjoint A B := by
    apply disjoint_left.mpr
    rintro x ⟨v, hv, rfl⟩ ⟨w, hw, hEq⟩
    have : w = v := Subtype.ext hEq
    exact hw (this.symm ▸ hv)
  have hCover : A ∪ B = f ⁻¹' Ioo a l := by
    change (Subtype.val : O → M) '' (j ⁻¹' A₀) ∪ Subtype.val '' (j ⁻¹' A₀ᶜ) = _
    rw [← image_union, ← preimage_union, union_compl_self, preimage_univ, image_univ, Subtype.range_coe]
    rfl
  have hAN : A.Nonempty := by
    let x : O := ⟨p.val, hpa, hpl⟩
    refine ⟨p.val, x, ?_, rfl⟩
    have hFixed := morseGradientFlow_fixes_chart_center (c p) G.flow (hUS p) (hModel p) (hpU p) (h₀ p)
    change Tendsto (fun t => G.flow (p.val, t)) atBot (𝓝 p.val)
    simpa only [hFixed] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => p.val) atBot (𝓝 p.val))
  have hBN : B.Nonempty := by
    obtain ⟨x, hx⟩ := hBelow
    let y : O := ⟨x, hx.1, hx.2.trans hpl⟩
    refine ⟨x, y, ?_, rfl⟩
    intro h
    have hLim : Tendsto (fun t => G.flow (x, t)) atBot (𝓝 p.val) := h
    have hMono := monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp))
      G.field G.flow G.integral_curve G.nonnegative_height x
    have hLe : f p.val ≤ f (G.flow (x, 0)) :=
      le_of_tendsto ((hf.continuous.tendsto p.val).comp hLim)
        ((eventually_le_atBot 0).mono (fun _ ht => hMono ht))
    rw [G.flow_zero] at hLe
    exact hx.2.not_ge hLe
  let Q := {q : Crit // f q.val ∈ Icc l b}
  let qM (q : Q) := q.val.val
  have hQB (q : Q) : f (qM q) ∈ Icc a b := ⟨hl.1.le.trans q.property.1, q.property.2⟩
  have hQL (q : Q) : l < f (qM q) := q.property.1.lt_of_ne (fun h => hRl _ h.symm q.val.property)
  have hInd (q : Q) : morseCriticalIndex (I := I) f (qM q) = 1 := by
    have hTop := (hCut (qM q) q.val.property (hQB q)).2.mp (hQL q)
    have hBot := hLow (qM q) q.val.property (hQB q)
    omega
  let S := f '' {x | mfderiv (J I) R f x = 0}
  obtain ⟨δ, hδ, hGap⟩ := exists_uniform_gap_between_finite_real_heights (hFinite.image f)
  have hVal (q : Crit) : f q.val ∈ S := mem_image_of_mem f q.property
  have hLoc (q : Q) :
      ∃ R₀ > 0, ∀ z ∈ ball (0 : D q.val × E q.val) R₀,
        z ∈ (c q.val).target ∧ (c q.val).symm z ∈ U q.val := by
    have hOpen : IsOpen (c q.val '' U q.val) :=
      (c q.val).isOpen_image_of_subset_source (hU q.val) (hUS q.val)
    obtain ⟨R₀, hR, hSub⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds
      (show (0 : D q.val × E q.val) ∈ c q.val '' U q.val from ⟨qM q, hpU q.val, h₀ q.val⟩))
    refine ⟨R₀, hR, ?_⟩
    rintro z hz
    obtain ⟨x, hx, rfl⟩ := hSub hz
    refine ⟨(c q.val).map_source (hUS q.val hx), ?_⟩
    rwa [(c q.val).left_inv (hUS q.val hx)]
  choose R₀ hR hBall using hLoc
  have hStable (q : Q) := exists_morseGradientFlow_stable_unstable_disks
    (c q.val) (hUS q.val (hpU q.val)) (h₀ q.val) G.flow (hU q.val) (hpU q.val) (hUS q.val) (hModel q.val)
  choose ρ hρ hStableNeg _ using hStable
  let r (q : Q) := min (min (R₀ q / 2) (ρ q / 2))
    (min 1 (min (δ / 2) ((f (qM q) - l) / 2)))
  have hr (q : Q) : 0 < r q :=
    lt_min (lt_min (half_pos (hR q)) (half_pos (hρ q)))
      (lt_min zero_lt_one (lt_min (half_pos hδ) (half_pos (sub_pos.mpr (hQL q)))))
  have hrR (q : Q) : r q < R₀ q :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (hR q))
  have hrρ (q : Q) : r q < ρ q :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (hρ q))
  have hrOne (q : Q) : r q ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrδ (q : Q) : r q ≤ δ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrl (q : Q) : r q ≤ (f (qM q) - l) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hSq (q : Q) : r q ^ 2 ≤ r q := by rw [pow_two]; exact mul_le_of_le_one_right (hr q).le (hrOne q)
  let b₀ (q : Q) := f (qM q) - r q ^ 2
  have hbl (q : Q) : l < b₀ q := by dsimp [b₀]; linarith [hSq q, hrl q, hQL q]
  have hbu (q : Q) : b₀ q < f (qM q) := sub_lt_self _ (sq_pos_of_pos (hr q))
  have hN (q : Q) : Nonempty (sphere (0 : D q.val) (r q)) := by
    let : Nontrivial (D q.val) := Module.nontrivial_of_finrank_pos (by rw [hD q.val, hInd q]; decide)
    exact (NormedSpace.sphere_nonempty.mpr (hr q).le).to_subtype
  have hLevel (q : Q) (v : sphere (0 : D q.val) (r q)) :
      f ((c q.val).symm (v.val, 0)) = b₀ q := by
    have hv := mem_sphere_zero_iff_norm.mp v.property
    have hT : (v.val, (0 : E q.val)) ∈ (c q.val).target :=
      (hBall q (v.val, 0) (by
        rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), hv]
        exact hrR q)).1
    simpa only [(c q.val).right_inv hT, quadraticMorseFunction, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), hv, zero_sub, zero_add, b₀, sub_eq_add_neg] using
        hQ q.val ((c q.val).symm (v.val, 0)) ((c q.val).map_target hT)
  have hForward (q : Q) (v : sphere (0 : D q.val) (r q)) :
      Tendsto (fun t => G.flow ((c q.val).symm (v.val, 0), t)) atTop (𝓝 (qM q)) :=
    (hStableNeg q v.val ((mem_sphere_zero_iff_norm.mp v.property).trans_lt (hrρ q))).2
  have hNoUpper (q : Q) (v : sphere (0 : D q.val) (r q)) (j : Q) :
      ¬ Tendsto (fun t => G.flow ((c q.val).symm (v.val, 0), t)) atBot (𝓝 (qM j)) := by
    intro h
    by_cases hLt : f (qM j) < f (qM q)
    · exact hNo j.val q.val (hQB j) (hQB q) hLt (hInd j) (hInd q)
        ⟨(c q.val).symm (v.val, 0), h, hForward q v⟩
    · let x := (c q.val).symm (v.val, 0)
      have hMono := monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp))
        G.field G.flow G.integral_curve G.nonnegative_height x
      have hLe : f (qM j) ≤ f (G.flow (x, 0)) :=
        le_of_tendsto ((hf.continuous.tendsto (qM j)).comp h)
          ((eventually_le_atBot 0).mono (fun _ ht => hMono ht))
      rw [G.flow_zero, show f x = b₀ q from hLevel q v] at hLe
      exact hLt (hLe.trans_lt (hbu q))
  obtain ⟨q, u, v, hu, hv⟩ := exists_morse_descending_sphere_linking_both_lower_parts
    f hf G.field G.flow G.smooth_flow.continuous G.flow_zero G.integral_curve G.flow_add G.nonnegative_height
    hl.1 hl.2 (hCompact l b) hConn hDistinct
    (fun x hx => hPos x ⟨hl.1.le.trans hx.1, hx.2⟩)
    qM (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun q => q.property.1)
    (fun x hx h => ⟨⟨⟨x, h⟩, hx⟩, rfl⟩)
    (fun q => c q.val) (fun q => h₀ q.val) (fun q => U q.val) (fun q => hU q.val)
    (fun q => hpU q.val) (fun q => hUS q.val) (fun q => hModel q.val)
    r R₀ hr hrR hBall hN
    (fun q v => hLevel q v ▸ ⟨hl.1.trans (hbl q), (hbu q).trans_le (hQB q).2⟩)
    hNoUpper hA hB hDis hCover hAN hBN
  have hu' : Tendsto (fun t => G.flow ((c q.val).symm (u.val, 0), t)) atBot (𝓝 p.val) := by
    obtain ⟨t, w, hw, hEq⟩ := hu
    have hLim : Tendsto (fun t => G.flow (w.val, t)) atBot (𝓝 p.val) := hw
    apply (tendsto_atBot_orbit_time_shift_iff G.flow G.flow_zero G.flow_add _ _ t).mp
    rwa [← hEq]
  have hv' : ¬ Tendsto (fun t => G.flow ((c q.val).symm (v.val, 0), t)) atBot (𝓝 p.val) := by
    obtain ⟨t, w, hw, hEq⟩ := hv
    intro h
    apply hw
    change Tendsto (fun t => G.flow (w.val, t)) atBot (𝓝 p.val)
    rw [hEq]
    exact tendsto_atBot_orbit_of_time_shift G.flow G.flow_add h t
  have hSlope (x : M) (hx : f x = b₀ q) : (0 : ℝ) < mfderiv (J I) R f x (G.field x) := by
    apply hPos x ⟨hx ▸ (hl.1.trans (hbl q)).le, hx.symm ▸ (hbu q).le.trans (hQB q).2⟩
    intro h
    have hlt : f x < f (qM q) := hx.trans_lt (hbu q)
    have hGap' := hGap (f x) (hVal ⟨x, h⟩) (f (qM q)) (hVal q.val) hlt
    dsimp [b₀] at hx
    linarith [hSq q, hrδ q]
  exact ⟨q.val, b₀ q, hQB q, hInd q, ⟨hpl.trans (hbl q), hbu q⟩, hSlope,
    exists_unique_index_one_morse_connection_of_distinct_branches f hf G.field G.smooth_field
      G.flow G.smooth_flow G.flow_zero G.integral_curve G.flow_add G.nonnegative_height
      (c q.val) (h₀ q.val) (hU q.val) (hpU q.val) (hUS q.val) (hModel q.val)
      ((hD q.val).trans (hInd q)) (hr q) (hrR q) (hbu q) (hBall q) (hLevel q) hSlope
      u v hu' (hForward q u) hv'⟩

end

end Uniruledness.AbelianCover
