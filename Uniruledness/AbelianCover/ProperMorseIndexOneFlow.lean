import Uniruledness.AbelianCover.FiniteIndexOneMorseFlowPerturbation
import Uniruledness.AbelianCover.FiniteEqualIndexMorseFlowPerturbation
import Uniruledness.AbelianCover.ProperMorseGradientFlowCharts

/-! A proper Morse height admits a gradient-like flow
without connecting trajectories among its index-one
critical points in a given compact band. -/

namespace Uniruledness.AbelianCover

open Bundle Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

/-- A finite set of real heights has a uniform positive
separation between every two distinct heights. -/
theorem exists_uniform_gap_between_finite_real_heights {S : Set ℝ} (hS : S.Finite) :
    ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, x < y → x + δ ≤ y := by
  let T := {t : ℝ | ∃ x ∈ S, ∃ y ∈ S, x < y ∧ t = y - x}
  have hT : T.Finite := ((hS.prod hS).image (fun z : ℝ × ℝ => z.2 - z.1)).subset (by
    rintro t ⟨x, hx, y, hy, _, rfl⟩
    exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩)
  have h₀ : (0 : ℝ) ∈ Tᶜ := by
    rintro ⟨x, _, y, _, h, hEq⟩
    linarith
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (hT.isClosed.isOpen_compl.mem_nhds h₀)
  refine ⟨δ, hδ, fun x hx y hy h => ?_⟩
  by_contra! hlt
  have hMem : y - x ∈ ball (0 : ℝ) δ := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr h)]
    linarith
  exact (hBall hMem) ⟨x, hx, y, hy, h, rfl⟩

set_option maxHeartbeats 17000000 in
set_option maxRecDepth 1900 in
/-- The gradient flow of a proper Morse height may be
chosen to have no ascending connections between critical
points of a fixed positive index in the band. It still agrees with the
quadratic Morse models near every critical point. -/
theorem exists_proper_morse_flow_without_equal_positive_index_connections_in_band
    {k : ℕ} (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J I) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J I) R f p = 0})
    (hMorse : ∀ p, mfderiv (J I) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det)
    {a b : ℝ} (hRa : ∀ x, f x = a → mfderiv (J I) R f x ≠ 0)
    (hRb : ∀ x, f x = b → mfderiv (J I) R f x ≠ 0)
    {d : ℕ} (hDim : Fintype.card I = d + 1) :
    let Crit := {p : M // mfderiv (J I) R f p = 0}
    let H (p : Crit) := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p.val) 0
    ∃ hH : ∀ p : Crit, (H p).IsSymm,
      let D (p : Crit) := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H p) (hH p) i}
      let E (p : Crit) := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) (hH p) i}
      ∃ (c : ∀ p : Crit, OpenPartialHomeomorph M (D p × E p)) (U : Crit → Set M)
        (G : CompactGradientLikeFlow (D := I → ℝ) f),
        (∀ p, IsOpen (U p) ∧ p.val ∈ U p ∧ U p ⊆ (c p).source ∧ c p p.val = 0 ∧
          ContMDiffOn (J I) 𝓘(ℝ, D p × E p) ∞ (c p) (c p).source ∧
          ContMDiffOn 𝓘(ℝ, D p × E p) (J I) ∞ (c p).symm (c p).target ∧
          (∀ x ∈ (c p).source, f x = f p.val + quadraticMorseFunction (c p x)) ∧
          ∀ x ∈ U p, G.field x = morseChartGradientField (c p) x) ∧
        (∀ x, f x ∈ Icc a b → mfderiv (J I) R f x ≠ 0 →
          (0 : ℝ) < mfderiv (J I) R f x (G.field x)) ∧
        ∀ p q : Crit, f p.val ∈ Icc a b → f q.val ∈ Icc a b → f p.val < f q.val →
          morseCriticalIndex (I := I) f p.val = k + 1 → morseCriticalIndex (I := I) f q.val = k + 1 →
          ¬ G.connects p.val q.val := by
  classical
  dsimp only
  let Crit := {p : M // mfderiv (J I) R f p = 0}
  let H (p : Crit) := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p.val) 0
  let : Finite Crit := hFinite.to_subtype
  have hCharts (p : Crit) :
      ∃ hH : (H p).IsSymm,
        ∃ c : OpenPartialHomeomorph M
            (EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H p) hH i} ×
              EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) hH i}),
          p.val ∈ c.source ∧ c p.val = 0 ∧
          ContMDiffOn (J I) 𝓘(ℝ, _) ∞ c c.source ∧
          ContMDiffOn 𝓘(ℝ, _) (J I) ∞ c.symm c.target ∧
          ∀ x ∈ c.source, f x = f p.val + quadraticMorseFunction (c x) :=
    exists_manifoldSmoothMorseNormalForm_with_signature f p.val hf p.property (hMorse p.val p.property)
  choose hH c hpC h₀ hc hci hQ using hCharts
  let D (p : Crit) := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H p) (hH p) i}
  let E (p : Crit) := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) (hH p) i}
  let c' (p : Crit) : OpenPartialHomeomorph M (D p × E p) := c p
  obtain ⟨A, U, hU, hPos⟩ :=
    exists_compactGradientLikeFlow_matching_proper_morse_charts f hf hCompact hFinite c' hc hci hpC h₀ hQ a b
  let Q := {p : Crit // f p.val ∈ Icc a b ∧ morseCriticalIndex (I := I) f p.val = k + 1}
  let p (q : Q) := q.val.val
  let S := insert a (insert b (f '' {x | mfderiv (J I) R f x = 0}))
  have hS : S.Finite := ((hFinite.image f).insert b).insert a
  obtain ⟨δ, hδ, hGap⟩ := exists_uniform_gap_between_finite_real_heights hS
  have hVal (x : Crit) : f x.val ∈ S :=
    mem_insert_of_mem _ (mem_insert_of_mem _ (mem_image_of_mem f x.property))
  have hRad (q : Q) : ∃ ρ > 0, ball (0 : D q.val × E q.val) ρ ⊆ c' q.val '' U q.val := by
    have hOpen : IsOpen (c' q.val '' U q.val) :=
      (c' q.val).isOpen_image_of_subset_source (hU q.val).1 (hU q.val).2.2.1
    have h0 : (0 : D q.val × E q.val) ∈ c' q.val '' U q.val :=
      ⟨p q, (hU q.val).2.1, h₀ q.val⟩
    exact Metric.mem_nhds_iff.mp (hOpen.mem_nhds h0)
  choose ρ hρ hρU using hRad
  let r (q : Q) := min (ρ q / 4) (min 1 (δ / 32))
  let s (q : Q) := r q ^ 2
  have hr (q : Q) : 0 < r q := lt_min (div_pos (hρ q) (by norm_num))
    (lt_min zero_lt_one (div_pos hδ (by norm_num)))
  have hs (q : Q) : 0 < s q := sq_pos_of_pos (hr q)
  have hSmall (q : Q) : 8 * s q ≤ δ / 4 := by
    have h₁ : r q ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h₂ : r q ≤ δ / 32 := (min_le_right _ _).trans (min_le_right _ _)
    have h₃ := mul_le_of_le_one_right (hr q).le h₁
    dsimp [s]
    nlinarith
  let l (q : Q) := f (p q) - 8 * s q
  let a₀ (q : Q) := f (p q) - 7 * s q
  let a₁ (q : Q) := f (p q) - 6 * s q
  let a₂ (q : Q) := f (p q) - 5 * s q
  let b₀ (q : Q) := f (p q) - s q
  let u (q : Q) := f (p q) - s q / 2
  have hSep (j q : Q) (h : f (p j) < f (p q)) : f (p j) < l q := by
    have h := hGap (f (p j)) (hVal j.val) (f (p q)) (hVal q.val) h
    dsimp [l]
    linarith [hSmall q]
  have hWin (q : Q) : Icc (l q) (u q) ⊆ Icc a b := by
    have ha : a < f (p q) :=
      q.property.1.1.lt_of_ne (fun h => hRa (p q) h.symm q.val.property)
    have ha' := hGap a (mem_insert _ _) (f (p q)) (hVal q.val) ha
    exact Icc_subset_Icc (by dsimp [l]; linarith [hSmall q])
      (by dsimp [u]; linarith [q.property.1.2, hs q])
  have hReg (q : Q) (x : M) (hx : f x ∈ Icc (l q) (u q)) : mfderiv (J I) R f x ≠ 0 := by
    intro h
    have hlt : f x < f (p q) := by dsimp [u] at hx; linarith [hx.2, hs q]
    have hGap' := hGap (f x) (hVal ⟨x, h⟩) (f (p q)) (hVal q.val) hlt
    dsimp [l] at hx
    linarith [hx.1, hSmall q]
  let Off := ⋂ q : Q, (f ⁻¹' Icc (a₁ q) (a₂ q))ᶜ
  have hOff : IsOpen Off := isOpen_iInter_of_finite
    (fun _ => (isClosed_Icc.preimage hf.continuous).isOpen_compl)
  let U' (x : Crit) := U x ∩ Off
  have hpOff (x : Crit) : x.val ∈ Off := by
    apply mem_iInter.mpr
    intro q hx
    have h : f x.val ∈ Icc (a₁ q) (a₂ q) := hx
    have hx' : f x.val ∈ Icc (l q) (u q) :=
      ⟨by dsimp [l, a₁] at *; linarith [h.1, hs q], by dsimp [u, a₂] at *; linarith [h.2, hs q]⟩
    exact hReg q x.val hx' x.property
  have hBall (q : Q) (z : D q.val × E q.val) (hz : z ∈ ball 0 (2 * r q)) :
      z ∈ (c' q.val).target ∧ (c' q.val).symm z ∈ U' q.val := by
    have hR : 2 * r q < ρ q := by
      have h := min_le_left (ρ q / 4) (min 1 (δ / 32))
      dsimp [r]
      linarith [hρ q]
    obtain ⟨x, hxU, he⟩ := hρU q (ball_subset_ball hR.le hz)
    have hxS := (hU q.val).2.2.1 hxU
    have hxInv : (c' q.val).symm z = x := he ▸ (c' q.val).left_inv hxS
    refine ⟨he ▸ (c' q.val).map_source hxS, ?_⟩
    rw [hxInv]
    refine ⟨hxU, mem_iInter.mpr ?_⟩
    have hZ : ‖z‖ < 2 * r q := mem_ball_zero_iff.mp hz
    rw [Prod.norm_def, max_lt_iff] at hZ
    have hForm : f x = f (p q) + (‖z.2‖ ^ 2 - ‖z.1‖ ^ 2) := by
      simpa only [← he, quadraticMorseFunction] using hQ q.val x hxS
    have hZ₁ : ‖z.1‖ ^ 2 < 4 * s q := by dsimp [s]; nlinarith [norm_nonneg z.1, hr q, hZ.1]
    have hZ₂ : ‖z.2‖ ^ 2 < 4 * s q := by dsimp [s]; nlinarith [norm_nonneg z.2, hr q, hZ.2]
    intro j hj
    have hj' : f x ∈ Icc (a₁ j) (a₂ j) := hj
    have hxl : f (p q) - 4 * s q < f x := by nlinarith [sq_nonneg ‖z.2‖]
    have hxu : f x < f (p q) + 4 * s q := by nlinarith [sq_nonneg ‖z.1‖]
    rcases lt_trichotomy (f (p j)) (f (p q)) with h | h | h
    · have hG := hGap (f (p j)) (hVal j.val) (f (p q)) (hVal q.val) h
      dsimp [a₂] at hj'
      linarith [hj'.2, hs j, hSmall q]
    · have heq : j = q := Subtype.ext (Subtype.ext (hDistinct j.val.property q.val.property h))
      subst j
      dsimp [a₂] at hj'
      linarith [hj'.2, hs q]
    · have hG := hGap (f (p q)) (hVal q.val) (f (p j)) (hVal j.val) h
      dsimp [a₁] at hj'
      linarith [hj'.1, hSmall j, hSmall q]
  have hD₁ (q : Q) : finrank ℝ (D q.val) = k + 1 :=
    (morseCriticalIndex_eq_finrank f (p q) (hH q.val)).symm.trans q.property.2
  have hE₁ (q : Q) : k + finrank ℝ (E q.val) < d + 1 := by
    have he : finrank ℝ (D q.val) + finrank ℝ (E q.val) = Fintype.card I := by
      simp only [D, E, finrank_euclideanSpace, Fintype.card_subtype_compl]
      exact Nat.add_sub_of_le (Fintype.card_subtype_le (morseNegativeEigenvalue (H q.val) (hH q.val)))
    rw [hD₁ q] at he
    omega
  have hRef (q : Q) (v : sphere (0 : D q.val) (r q)) :
      f ((c' q.val).symm (v.val, 0)) = b₀ q := by
    have hv := mem_sphere_zero_iff_norm.mp v.property
    have hT : (v.val, (0 : E q.val)) ∈ (c' q.val).target :=
      (hBall q (v.val, 0) (by
        rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), hv]
        linarith [hr q])).1
    have h := hQ q.val ((c' q.val).symm (v.val, 0)) ((c' q.val).map_target hT)
    change f ((c' q.val).symm (v.val, 0)) = f (p q) + quadraticMorseFunction (c' q.val ((c' q.val).symm (v.val, 0))) at h
    simpa only [(c' q.val).right_inv hT, quadraticMorseFunction, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      hv, zero_sub, zero_add, b₀, s, sub_eq_add_neg] using h
  have hp : Injective (f ∘ p) := by
    intro x y he
    exact Subtype.ext (Subtype.ext (hDistinct x.val.property y.val.property he))
  obtain ⟨G, hSlope, hNot, hNo⟩ :=
    exists_no_connections_between_equal_index_points_by_regular_strip_perturbations f hf hCompact p hp
      l a₀ a₁ a₂ b₀ u (fun q => by dsimp [l, a₀]; linarith [hs q])
      (fun q => by dsimp [a₀, a₁]; linarith [hs q])
      (fun q => by dsimp [a₁, a₂]; linarith [hs q]) (fun q => by dsimp [a₂, b₀]; linarith [hs q])
      (fun q => by dsimp [b₀, u]; linarith [hs q]) (fun q => by dsimp [b₀]; linarith [hs q])
      hSep hDim hD₁ hE₁ (fun q => c' q.val) (fun q => hci q.val) (fun q => h₀ q.val)
      (fun q => U' q.val) (fun q => (hU q.val).1.inter hOff)
      (fun q => ⟨(hU q.val).2.1, hpOff q.val⟩) (fun q x hx => (hU q.val).2.2.1 hx.1)
      (fun j q x hx => mem_iInter.mp hx.2 q)
      r (fun q => 2 * r q) hr (fun q => by linarith [hr q]) hBall hRef A
      (fun q x hx => (hU q.val).2.2.2 x hx.1)
      (fun q x hx => hPos x (hWin q hx) (hReg q x hx))
  refine ⟨hH, c', U', G, ?_, ?_, ?_⟩
  · intro x
    refine ⟨(hU x).1.inter hOff, ⟨(hU x).2.1, hpOff x⟩, fun y hy => (hU x).2.2.1 hy.1,
      h₀ x, hc x, hci x, hQ x, fun y hy => ?_⟩
    exact (hNot y (fun q => mem_iInter.mp hy.2 q)).trans ((hU x).2.2.2 y hy.1)
  · intro x hx hCrit
    have he : mfderiv (J I) R f x (G.field x) = mfderiv (J I) R f x (A.field x) := hSlope x
    rw [he]
    exact hPos x hx hCrit
  · intro x y hx hy hxy hxI hyI
    exact hNo ⟨x, hx, hxI⟩ ⟨y, hy, hyI⟩ hxy

set_option maxHeartbeats 17000000 in
set_option maxRecDepth 1900 in
/-- The gradient flow of a proper Morse height may be
chosen to have no ascending connections between critical
points of index one in the band. It still agrees with the
quadratic Morse models near every critical point. -/
theorem exists_proper_morse_flow_without_index_one_connections_in_band
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J I) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J I) R f p = 0})
    (hMorse : ∀ p, mfderiv (J I) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det)
    {a b : ℝ} (hRa : ∀ x, f x = a → mfderiv (J I) R f x ≠ 0)
    (hRb : ∀ x, f x = b → mfderiv (J I) R f x ≠ 0)
    {d : ℕ} (hDim : Fintype.card I = d + 1) :
    let Crit := {p : M // mfderiv (J I) R f p = 0}
    let H (p : Crit) := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p.val) 0
    ∃ hH : ∀ p : Crit, (H p).IsSymm,
      let D (p : Crit) := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H p) (hH p) i}
      let E (p : Crit) := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) (hH p) i}
      ∃ (c : ∀ p : Crit, OpenPartialHomeomorph M (D p × E p)) (U : Crit → Set M)
        (G : CompactGradientLikeFlow (D := I → ℝ) f),
        (∀ p, IsOpen (U p) ∧ p.val ∈ U p ∧ U p ⊆ (c p).source ∧ c p p.val = 0 ∧
          ContMDiffOn (J I) 𝓘(ℝ, D p × E p) ∞ (c p) (c p).source ∧
          ContMDiffOn 𝓘(ℝ, D p × E p) (J I) ∞ (c p).symm (c p).target ∧
          (∀ x ∈ (c p).source, f x = f p.val + quadraticMorseFunction (c p x)) ∧
          ∀ x ∈ U p, G.field x = morseChartGradientField (c p) x) ∧
        (∀ x, f x ∈ Icc a b → mfderiv (J I) R f x ≠ 0 →
          (0 : ℝ) < mfderiv (J I) R f x (G.field x)) ∧
        ∀ p q : Crit, f p.val ∈ Icc a b → f q.val ∈ Icc a b → f p.val < f q.val →
          morseCriticalIndex (I := I) f p.val = 1 → morseCriticalIndex (I := I) f q.val = 1 →
          ¬ G.connects p.val q.val := by
  exact exists_proper_morse_flow_without_equal_positive_index_connections_in_band (k := 0)
    f hf hCompact hFinite hDistinct hMorse hRa hRb hDim

end

end Uniruledness.AbelianCover
