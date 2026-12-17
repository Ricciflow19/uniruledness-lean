import Uniruledness.AbelianCover.RegularLevelTwoBranchPerturbation
import Uniruledness.AbelianCover.IndexOneMorseConnection
import Uniruledness.AbelianCover.ProperMorseReorderingByDimension

/-! Change a gradient-like flow below an index-one point
so neither of its two descending branches goes into
one of the prescribed lower limit basins. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I D E M : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 11500000 in
/-- Removing lower backward limits from the two points of
the upper negative sphere removes all corresponding
connections to the index-one point. The perturbation
preserves every forward-convergent orbit with limit
strictly below its supporting height strip. -/
theorem exists_gradientFlow_isolating_index_one_point_from_lower_basins
    (f : M → ℝ) (hf : ContMDiff (Model I) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model I) x)
    (hW : ContMDiff (Model I) ((Model I).prod (Model I)) ∞
      (fun x => TotalSpace.mk' (I → ℝ) x (W x)))
    {K₀ : Set M} (hK₀ : IsCompact K₀) (hOff : ∀ x ∉ K₀, W x = 0)
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model I).prod R) (Model I) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model I) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model I) R f x (W x))
    {l u a₀ a₁ a₂ b : ℝ} (hl : l < a₀) (ha₀ : a₀ < a₁) (ha₁ : a₁ < a₂)
    (ha₂ : a₂ < b) (hb : b < u)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hPos : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (Model I) R f x (W x))
    {d : ℕ} (A : RegularLevelAtlas (I := I) f b d)
    (c : OpenPartialHomeomorph M (D × E)) {q : M} (hq₀ : c q = 0)
    {U : Set M} (hU : IsOpen U) (hqU : q ∈ U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : D × E, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
      (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧ c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z))
    (hDim : finrank ℝ D = 1)
    {r R₀ : ℝ} (hr : 0 < r) (hrR : r < R₀) (hbq : b < f q)
    (hBall : ∀ z ∈ ball (0 : D × E) R₀, z ∈ c.target ∧ c.symm z ∈ U)
    (hLevel : ∀ v : sphere (0 : D) r, f (c.symm (v.val, 0)) = b)
    (v : sphere (0 : D) r) (P : Set M) (hPB : P ⊆ f ⁻¹' Iio b)
    (hDense : ∀ S : Set {z : M // f z = b}, IsOpen S → S.Nonempty →
      ∃ w ∈ S, ∀ p ∈ P, ¬ Tendsto (fun t => Φ (w.val, t)) atBot (𝓝 p)) :
    ∃ (V : ∀ x : M, TangentSpace (Model I) x) (Ψ : M × ℝ → M) (K : Set M),
      IsCompact K ∧ (∀ x ∉ K, V x = 0) ∧
      ContMDiff (Model I) ((Model I).prod (Model I)) ∞
        (fun x => TotalSpace.mk' (I → ℝ) x (V x)) ∧
      ContMDiff ((Model I).prod R) (Model I) ∞ Ψ ∧
      (∀ z, Ψ (z, 0) = z) ∧ (∀ z, IsMIntegralCurve (I := Model I) (fun t => Ψ (z, t)) V) ∧
      (∀ z s t, Ψ (z, s + t) = Ψ (Ψ (z, s), t)) ∧
      (∀ z, mfderiv (Model I) R f z (V z) = mfderiv (Model I) R f z (W z)) ∧
      (∀ z, f z ∉ Icc a₁ a₂ → V z = W z) ∧
      (∀ z q', f q' < a₁ → Tendsto (fun t => Ψ (z, t)) atTop (𝓝 q') →
        ∀ t, Φ (z, t) = Ψ (z, t)) ∧
      ∀ z p, p ∈ P → Tendsto (fun t => Ψ (z, t)) atTop (𝓝 q) →
        ¬ Tendsto (fun t => Ψ (z, t)) atBot (𝓝 p) := by
  let N := {z : M // f z = b}
  have hNorm := mem_sphere_zero_iff_norm.mp v.property
  let w : sphere (0 : D) r := ⟨-v.val, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, hNorm])⟩
  let x : N := ⟨c.symm (v.val, 0), hLevel v⟩
  let y : N := ⟨c.symm (w.val, 0), hLevel w⟩
  have hT (z : sphere (0 : D) r) : (z.val, (0 : E)) ∈ c.target := by
    apply (hBall (z.val, 0) ?_).1
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), mem_sphere_zero_iff_norm.mp z.property]
    exact hrR
  have hxy : x ≠ y := by
    intro he
    have h := congrArg (Prod.fst : D × E → D) (c.symm.injOn (hT v) (hT w) (congrArg Subtype.val he))
    change v.val = -v.val at h
    have h2 : (2 : ℝ) • v.val = 0 := by
      rw [two_smul]
      nth_rw 1 [h]
      exact neg_add_cancel _
    exact (norm_pos_iff.mp (hNorm.symm ▸ hr)) ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  obtain ⟨V, Ψ, hV, hΨ, hZero', hCurve, hAdd', hSlope, hEq, hForw, hAvoid⟩ :=
    exists_gradientFlow_avoiding_limits_at_two_reference_points f hf W hW hK₀ hOff
      Φ hΦ hZero hFlow hAdd hNonneg hl ha₀ ha₁ ha₂ hb hK hPos A x y hxy P hDense
  let K := K₀ ∪ f ⁻¹' Icc a₁ a₂
  have hCompact : IsCompact K := hK₀.union
    (hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
      (preimage_mono (Icc_subset_Icc (hl.trans ha₀ |>.le) (ha₂.trans hb |>.le))))
  refine ⟨V, Ψ, K, hCompact, ?_, hV, hΨ, hZero', hCurve, hAdd', hSlope, hEq, ?_, ?_⟩
  · intro z hz
    exact (hEq z (fun h => hz (Or.inr h))).trans (hOff z (fun h => hz (Or.inl h)))
  · intro z q' hq' hLim
    exact eq_gradientFlows_of_forward_limit_below_unchanged_height f hf W V Φ Ψ
      (hW.of_le (by simp)) hΨ.continuous hZero hZero' hFlow hCurve
      (fun x => (hSlope x).symm ▸ hNonneg x) (fun x hx => hEq x (fun h => hx.not_ge h.1)) hq' hLim
  · intro z p hp hzQ hzP
    obtain ⟨t, ht⟩ := exists_orbit_hit_between_limit_heights f hf.continuous Ψ hΨ.continuous
      (hPB hp) hbq hzP hzQ
    let m : N := ⟨Ψ (z, t), ht⟩
    have hmQ := (hForw m q).mp (tendsto_atTop_orbit_of_time_shift Ψ hAdd' hzQ t)
    have hmP := tendsto_atBot_orbit_of_time_shift Ψ hAdd' hzP t
    have hAt : m.val = x.val ∨ m.val = y.val :=
      mem_index_one_negative_sphere_of_forward_limit_at_common_height f hf W Φ hZero hFlow hAdd hNonneg
        c hq₀ hU hqU hUS hModel hDim hr hrR hbq hBall hLevel
        (fun z hz => hPos z ⟨by linarith, by linarith⟩) v m.property hmQ
    rcases hAt with h | h
    · exact (hAvoid p hp).1 (h ▸ hmP)
    · exact (hAvoid p hp).2 (h ▸ hmP)

end

end Uniruledness.AbelianCover
