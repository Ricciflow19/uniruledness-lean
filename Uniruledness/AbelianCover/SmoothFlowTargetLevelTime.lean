import Uniruledness.AbelianCover.GradientOrbitLimitTransport

/-! On a compact regular band, the time needed to reach a
level varies smoothly in both the initial point and the
destination height. -/

namespace Uniruledness.AbelianCover

open Bundle Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := Model ℝ

set_option maxHeartbeats 5400000 in
/-- Smooth hitting time for every destination level in the
same compact regular band. The starting point and target
height are independent parameters. -/
theorem exists_smooth_flow_targetLevel_time
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model E) x)
    (hW : ContMDiff (Model E) ((Model E).prod (Model E)) ∞ (fun x => TotalSpace.mk' E x (W x)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model E).prod R) (Model E) ∞ Φ)
    (hZero : ∀ p, Φ (p, 0) = p)
    (hFlow : ∀ p, IsMIntegralCurve (I := Model E) (fun t => Φ (p, t)) W)
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model E) R f x (W x))
    {l u : ℝ} (hK : IsCompact (f ⁻¹' Icc l u))
    (hPos : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (Model E) R f x (W x)) :
    let U := (f ⁻¹' Ioo l u) ×ˢ Ioo l u
    ∃ τ : M × ℝ → ℝ, ContMDiffOn ((Model E).prod R) R ∞ τ U ∧
      ∀ x b, f x ∈ Ioo l u → b ∈ Ioo l u →
        f (Φ (x, τ (x, b))) = b ∧ ∀ t, f (Φ (x, t)) = b → t = τ (x, b) := by
  dsimp only
  let U := (f ⁻¹' Ioo l u) ×ˢ Ioo l u
  let G (z : (M × ℝ) × ℝ) := f (Φ (z.1.1, z.2)) - z.1.2
  have hG : ContMDiff (((Model E).prod R).prod R) R ∞ G :=
    (hf.comp (hΦ.comp ((contMDiff_fst.fst).prodMk contMDiff_snd))).sub contMDiff_fst.snd
  have hU : IsOpen U := (isOpen_Ioo.preimage hf.continuous).prod isOpen_Ioo
  obtain ⟨δ, hδ, hSlope⟩ :=
    exists_positive_heightSlope_lowerBound_on_compact f hf W hW hK hPos
  let D (x : M) : ℝ := mfderiv (Model E) R f x (W x)
  have hDer (x : M) (t : ℝ) : HasDerivAt (fun s => f (Φ (x, s))) (D (Φ (x, t))) t :=
    hasDerivAt_height_along_integralCurve f (hf.mdifferentiable (by simp)) W (hFlow x) t
  have hHit (x b) (hx : f x ∈ Ioo l u) (hb : b ∈ Ioo l u) : ∃! t, f (Φ (x, t)) = b := by
    let g (t : ℝ) := f (Φ (x, t))
    have hDiff : Differentiable ℝ g := fun t => (hDer x t).differentiableAt
    have hMono : Monotone g := monotone_of_deriv_nonneg hDiff (fun t => by
      rw [(hDer x t).deriv]
      exact hNonneg _)
    have hg₀ : g 0 = f x := congrArg f (hZero x)
    have hAt (t : ℝ) (ht : g t ∈ uIcc (g 0) b) : δ ≤ deriv g t := by
      rw [(hDer x t).deriv]
      have hLow : g 0 ∈ Icc l u := hg₀.symm ▸ Ioo_subset_Icc_self hx
      exact hSlope _ ((uIcc_subset_Icc hLow (Ioo_subset_Icc_self hb)) ht)
    rcases lt_trichotomy (g 0) b with hlb | he | hgb
    · exact exists_unique_higher_level_of_monotone g hDiff hMono hlb hδ
        (fun t ht => hAt t (uIcc_of_le hlb.le ▸ ht))
    · refine ⟨0, he, ?_⟩
      intro t ht
      exact eq_orbit_times_of_same_regular_height f hf W Φ hFlow hNonneg
        (fun y hy => hPos y (hy.symm ▸ Ioo_subset_Icc_self hb)) x ht he
    · exact exists_unique_lower_level_of_monotone g hDiff hMono hgb hδ
        (fun t ht => hAt t (uIcc_of_ge hgb.le ▸ ht))
  have hZ (z : M × ℝ) (hz : z ∈ U) : ∃! t, G (z, t) = 0 := by
    obtain ⟨t, ht, hUnique⟩ := hHit z.1 z.2 hz.1 hz.2
    exact ⟨t, sub_eq_zero.mpr ht, fun s hs => hUnique s (sub_eq_zero.mp hs)⟩
  have hTrans (z : M × ℝ) (hz : z ∈ U) (t : ℝ) (ht : G (z, t) = 0) :
      ∃ d ≠ 0, HasDerivAt (fun s => G (z, s)) d t := by
    have hHit' : f (Φ (z.1, t)) = z.2 := sub_eq_zero.mp ht
    have hIn : f (Φ (z.1, t)) ∈ Icc l u := hHit'.symm ▸ Ioo_subset_Icc_self hz.2
    exact ⟨D (Φ (z.1, t)), ne_of_gt (hPos _ hIn), (hDer z.1 t).sub_const z.2⟩
  let : ChartedSpace (E × ℝ) (M × ℝ) :=
    inferInstanceAs (ChartedSpace (ModelProd E ℝ) (M × ℝ))
  let : IsManifold (Model (E × ℝ)) ∞ (M × ℝ) := by
    rw [show Model (E × ℝ) = (Model E).prod R from modelWithCornersSelf_prod]
    exact IsManifold.prod M ℝ
  have hG' : ContMDiff ((Model (E × ℝ)).prod R) R ∞ G := by
    rw [show Model (E × ℝ) = (Model E).prod R from modelWithCornersSelf_prod]
    exact hG
  obtain ⟨τ, hτ, hτG⟩ := exists_smooth_level_hitting_time_of_unique G hG' 0 hU hZ hTrans
  refine ⟨τ, ?_, fun x b hx hb => ?_⟩
  · rw [← show Model (E × ℝ) = (Model E).prod R from modelWithCornersSelf_prod]
    exact hτ
  · have hzU : (x, b) ∈ U := ⟨hx, hb⟩
    have hT : f (Φ (x, τ (x, b))) = b := sub_eq_zero.mp (hτG (x, b) hzU)
    obtain ⟨s, _, hs⟩ := hHit x b hx hb
    exact ⟨hT, fun t ht => (hs t ht).trans (hs _ hT).symm⟩

end

end Uniruledness.AbelianCover
