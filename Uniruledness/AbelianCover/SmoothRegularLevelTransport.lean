import Uniruledness.AbelianCover.SmoothLocalLevelHitting
import Uniruledness.AbelianCover.MonotoneLevelCrossing
import Uniruledness.AbelianCover.RegularBandFlow
import Uniruledness.AbelianCover.CompactNondecreasingHeightField

/-! A specified gradient-like flow transports regular levels
smoothly even when its height derivative is not constant. -/

namespace Uniruledness.AbelianCover

open Bundle Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := Model ℝ

set_option maxHeartbeats 4200000 in
/-- A smooth globally height-nondecreasing flow, with a
strictly positive lower slope bound across a closed regular
band, has unique smooth times for a nonzero prescribed
height shift inside that band. -/
theorem exists_smooth_flow_time_of_regular_height_shift
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model E) x) (Φ : M × ℝ → M)
    (hΦ : ContMDiff ((Model E).prod R) (Model E) ∞ Φ)
    (hZero : ∀ p, Φ (p, 0) = p)
    (hFlow : ∀ p, IsMIntegralCurve (I := Model E) (fun t => Φ (p, t)) W)
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model E) R f x (W x))
    {l u δ : ℝ} (hδ : 0 < δ)
    (hSlope : ∀ x, f x ∈ Icc l u → δ ≤ mfderiv (Model E) R f x (W x))
    {d : ℝ} (hd : d ≠ 0) :
    let U := {x : M | f x ∈ Ioo l u ∧ f x + d ∈ Ioo l u}
    ∃ τ : M → ℝ, ContMDiffOn (Model E) R ∞ τ U ∧
      ∀ x ∈ U, f (Φ (x, τ x)) = f x + d ∧
        ∀ t, f (Φ (x, t)) = f x + d → t = τ x := by
  dsimp only
  let U := {x : M | f x ∈ Ioo l u ∧ f x + d ∈ Ioo l u}
  let G (z : M × ℝ) := f (Φ z) - f z.1
  have hG : ContMDiff ((Model E).prod R) R ∞ G :=
    (hf.comp hΦ).sub (hf.comp contMDiff_fst)
  have hU : IsOpen U := (isOpen_Ioo.preimage hf.continuous).inter
    (isOpen_Ioo.preimage (hf.continuous.add continuous_const))
  let D (x : M) : ℝ := mfderiv (Model E) R f x (W x)
  have hDer (x : M) (t : ℝ) : HasDerivAt (fun s => G (x, s)) (D (Φ (x, t))) t :=
    (hasDerivAt_height_along_integralCurve f (hf.mdifferentiable (by simp)) W (hFlow x) t).sub_const (f x)
  have hGZero (x : M) : G (x, 0) = 0 := by simp [G, hZero]
  have hHeight (x : M) (t : ℝ) : f (Φ (x, t)) = f x + G (x, t) := by
    dsimp [G]
    ring
  have hHit (x : M) (hx : x ∈ U) : ∃! t, G (x, t) = d := by
    let g (t : ℝ) := G (x, t)
    have hDiff : Differentiable ℝ g := fun t => (hDer x t).differentiableAt
    have hMono : Monotone g := monotone_of_deriv_nonneg hDiff (fun t => by
      rw [(hDer x t).deriv]
      exact hNonneg _)
    have hAt (t : ℝ) (hx' : g t ∈ uIcc (g 0) d) : δ ≤ deriv g t := by
      rw [(hDer x t).deriv]
      apply hSlope
      have hu : g t ∈ uIcc 0 d := hGZero x ▸ hx'
      rw [hHeight]
      have hRange : f x + g t ∈ uIcc (f x) (f x + d) := by
        have h' : f x + g t ∈ Icc (f x + min 0 d) (f x + max 0 d) :=
          ⟨add_le_add_right hu.1 _, add_le_add_right hu.2 _⟩
        simpa only [uIcc, add_min, add_max, add_zero] using h'
      exact (uIcc_subset_Icc (Ioo_subset_Icc_self hx.1) (Ioo_subset_Icc_self hx.2)) hRange
    have hg₀ : g 0 = 0 := hGZero x
    rcases lt_or_gt_of_ne hd with hNeg | hPos
    · have hz : d < g 0 := by rw [hg₀]; exact hNeg
      exact exists_unique_lower_level_of_monotone g hDiff hMono hz hδ
        (fun t ht => hAt t (uIcc_of_ge hz.le ▸ ht))
    · have hz : g 0 < d := by rw [hg₀]; exact hPos
      exact exists_unique_higher_level_of_monotone g hDiff hMono hz hδ
        (fun t ht => hAt t (uIcc_of_le hz.le ▸ ht))
  have hTransverse (x : M) (hx : x ∈ U) (t : ℝ) (ht : G (x, t) = d) :
      ∃ ε ≠ 0, HasDerivAt (fun s => G (x, s)) ε t := by
    have hAt : f (Φ (x, t)) ∈ Icc l u := by
      rw [hHeight, ht]
      exact Ioo_subset_Icc_self hx.2
    exact ⟨D (Φ (x, t)), ne_of_gt (hδ.trans_le (hSlope _ hAt)), hDer x t⟩
  obtain ⟨τ, hτ, hτHit⟩ := exists_smooth_level_hitting_time_of_unique G hG d hU hHit hTransverse
  refine ⟨τ, hτ, fun x hx => ⟨(hHeight x _).trans (congrArg (f x + ·) (hτHit x hx)), ?_⟩⟩
  intro t ht
  have hgt : G (x, t) = d := (add_right_inj (a := f x)).mp ((hHeight x t).symm.trans ht)
  obtain ⟨s, _, hs⟩ := hHit x hx
  exact (hs t hgt).trans (hs (τ x) (hτHit x hx)).symm

set_option maxHeartbeats 3600000 in
/-- Using the specified flow, translation in height on a
regular band is a smooth partial diffeomorphism. Its inverse
follows the same flow for the opposite height shift. -/
theorem exists_flow_openPartialHomeomorph_of_regular_height_shift
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model E) x) (Φ : M × ℝ → M)
    (hΦ : ContMDiff ((Model E).prod R) (Model E) ∞ Φ)
    (hZero : ∀ p, Φ (p, 0) = p)
    (hFlow : ∀ p, IsMIntegralCurve (I := Model E) (fun t => Φ (p, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model E) R f x (W x))
    {l u δ : ℝ} (hδ : 0 < δ)
    (hSlope : ∀ x, f x ∈ Icc l u → δ ≤ mfderiv (Model E) R f x (W x))
    {d : ℝ} (hd : d ≠ 0) :
    ∃ S : OpenPartialHomeomorph M M,
      S.source = {x | f x ∈ Ioo l u ∧ f x + d ∈ Ioo l u} ∧
      S.target = {y | f y ∈ Ioo l u ∧ f y - d ∈ Ioo l u} ∧
      ContMDiffOn (Model E) (Model E) ∞ S S.source ∧
      ContMDiffOn (Model E) (Model E) ∞ S.symm S.target ∧
      ∀ x ∈ S.source, f (S x) = f x + d ∧ ∃ t, S x = Φ (x, t) := by
  let U := {x : M | f x ∈ Ioo l u ∧ f x + d ∈ Ioo l u}
  let V := {y : M | f y ∈ Ioo l u ∧ f y + -d ∈ Ioo l u}
  have hOpen (a : ℝ) : IsOpen {x : M | f x ∈ Ioo l u ∧ f x + a ∈ Ioo l u} :=
    (isOpen_Ioo.preimage hf.continuous).inter (isOpen_Ioo.preimage (hf.continuous.add continuous_const))
  obtain ⟨τ, hτ, hτEq⟩ :=
    exists_smooth_flow_time_of_regular_height_shift f hf W Φ hΦ hZero hFlow hNonneg hδ hSlope hd
  obtain ⟨σ, hσ, hσEq⟩ :=
    exists_smooth_flow_time_of_regular_height_shift f hf W Φ hΦ hZero hFlow hNonneg hδ hSlope (neg_ne_zero.mpr hd)
  let F (x : M) := Φ (x, τ x)
  let G (y : M) := Φ (y, σ y)
  have hF : ContMDiffOn (Model E) (Model E) ∞ F U :=
    hΦ.comp_contMDiffOn (contMDiffOn_id.prodMk hτ)
  have hG : ContMDiffOn (Model E) (Model E) ∞ G V :=
    hΦ.comp_contMDiffOn (contMDiffOn_id.prodMk hσ)
  have hFU (x : M) (hx : x ∈ U) : f (F x) = f x + d := (hτEq x hx).1
  have hGV (y : M) (hy : y ∈ V) : f (G y) = f y + -d := (hσEq y hy).1
  have hMapF : MapsTo F U V := fun x hx => by
    change f (F x) ∈ Ioo l u ∧ f (F x) + -d ∈ Ioo l u
    rw [hFU x hx, add_neg_cancel_right]
    exact ⟨hx.2, hx.1⟩
  have hMapG : MapsTo G V U := fun y hy => by
    change f (G y) ∈ Ioo l u ∧ f (G y) + d ∈ Ioo l u
    rw [hGV y hy, neg_add_cancel_right]
    exact ⟨hy.2, hy.1⟩
  have hReverse (x : M) (t : ℝ) : Φ (Φ (x, t), -t) = x := by
    rw [← hAdd, add_neg_cancel, hZero]
  have hUndoF (x : M) (hx : x ∈ U) : G (F x) = x := by
    have hHit : f (Φ (F x, -τ x)) = f (F x) + -d := by
      rw [show Φ (F x, -τ x) = x from hReverse x _, hFU x hx, add_neg_cancel_right]
    have he := (hσEq (F x) (hMapF hx)).2 (-τ x) hHit
    change Φ (F x, σ (F x)) = x
    rw [← he]
    exact hReverse x _
  have hUndoG (y : M) (hy : y ∈ V) : F (G y) = y := by
    have hHit : f (Φ (G y, -σ y)) = f (G y) + d := by
      rw [show Φ (G y, -σ y) = y from hReverse y _, hGV y hy, neg_add_cancel_right]
    have he := (hτEq (G y) (hMapG hy)).2 (-σ y) hHit
    change Φ (G y, τ (G y)) = y
    rw [← he]
    exact hReverse y _
  let S : OpenPartialHomeomorph M M :=
    { toFun := F
      invFun := G
      source := U
      target := V
      map_source' := hMapF
      map_target' := hMapG
      left_inv' := hUndoF
      right_inv' := hUndoG
      open_source := hOpen d
      open_target := hOpen (-d)
      continuousOn_toFun := hF.continuousOn
      continuousOn_invFun := hG.continuousOn }
  refine ⟨S, rfl, ?_, hF, hG, fun x hx => ⟨hFU x hx, τ x, rfl⟩⟩
  simp only [S, V, sub_eq_add_neg]

/-- A specified nondecreasing smooth flow with positive height
slope on a compact regular band transports its levels by a
smooth partial diffeomorphism. Compactness provides a uniform
lower bound on the slope. -/
theorem exists_flow_openPartialHomeomorph_on_compact_regular_band
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model E) x)
    (hW : ContMDiff (Model E) ((Model E).prod (Model E)) ∞ (fun x => TotalSpace.mk' E x (W x)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model E).prod R) (Model E) ∞ Φ)
    (hZero : ∀ p, Φ (p, 0) = p)
    (hFlow : ∀ p, IsMIntegralCurve (I := Model E) (fun t => Φ (p, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model E) R f x (W x))
    {l u : ℝ} (hK : IsCompact (f ⁻¹' Icc l u))
    (hPos : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (Model E) R f x (W x))
    {d : ℝ} (hd : d ≠ 0) :
    ∃ S : OpenPartialHomeomorph M M,
      S.source = {x | f x ∈ Ioo l u ∧ f x + d ∈ Ioo l u} ∧
      S.target = {y | f y ∈ Ioo l u ∧ f y - d ∈ Ioo l u} ∧
      ContMDiffOn (Model E) (Model E) ∞ S S.source ∧
      ContMDiffOn (Model E) (Model E) ∞ S.symm S.target ∧
      ∀ x ∈ S.source, f (S x) = f x + d ∧ ∃ t, S x = Φ (x, t) := by
  obtain ⟨δ, hδ, hSlope⟩ := exists_positive_heightSlope_lowerBound_on_compact f hf W hW hK hPos
  exact exists_flow_openPartialHomeomorph_of_regular_height_shift f hf W Φ hΦ hZero hFlow
    hAdd hNonneg hδ hSlope hd

end

end Uniruledness.AbelianCover
