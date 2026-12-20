import Uniruledness.AbelianCover.SmallVerticalDiffeomorphism
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A height-preserving germ with identity vertical derivative can
be extended by the identity outside any prescribed neighborhood. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold NNReal Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private abbrev J (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

private theorem exists_unit_bump_with_bounded_derivative :
    ∃ ψ : ContDiffBump (0 : V), ψ.rOut = 1 ∧ ∃ C > 0, ∀ z, ‖fderiv ℝ ψ z‖ ≤ C := by
  let ψ : ContDiffBump (0 : V) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hψ : ContDiff ℝ ∞ (ψ : V → ℝ) := ψ.contDiff
  have hD : Continuous (fun z => ‖fderiv ℝ ψ z‖) := (hψ.continuous_fderiv (by simp)).norm
  obtain ⟨z₀, _, hMax⟩ := (isCompact_closedBall (0 : V) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hD.continuousOn
  refine ⟨ψ, rfl, max 1 ‖fderiv ℝ ψ z₀‖, zero_lt_one.trans_le (le_max_left _ _), fun z => ?_⟩
  by_cases hz : z ∈ closedBall (0 : V) 1
  · exact (hMax hz).trans (le_max_right _ _)
  · have he : (ψ : V → ℝ) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem hz] with w hw
      exact ψ.zero_of_le_dist (le_of_not_ge fun h => hw h)
    rw [he.fderiv_eq]
    simp [zero_le_one.trans (le_max_left (1 : ℝ) ‖fderiv ℝ ψ z₀‖)]

/-- A smooth realization of a height-preserving germ with compact
support in the prescribed neighborhood. -/
def HasSupportedHeightGermExtension
    (O : Set (ℝ × V)) (m : ℝ) (L : Submodule ℝ V) (G : ℝ × V → ℝ × V) : Prop :=
  ∃ (K : Set (ℝ × V)) (T : OpenPartialHomeomorph (ℝ × V) (ℝ × V)),
    IsCompact K ∧ K ⊆ O ∧ T.source = univ ∧ T.target = univ ∧
    ContMDiff (J (ℝ × V)) (J (ℝ × V)) ∞ T ∧ ContMDiff (J (ℝ × V)) (J (ℝ × V)) ∞ T.symm ∧
    EqOn T id Kᶜ ∧ ((T : ℝ × V → ℝ × V) =ᶠ[𝓝 (m, 0)] G) ∧
    (∀ z : ℝ × V, (T z).1 = z.1) ∧ (∀ t : ℝ, T (t, (0 : V)) = (t, 0)) ∧
    ∀ z : ℝ × V, (T z).2 ∈ L ↔ z.2 ∈ L

set_option maxHeartbeats 14000000 in
/-- A smooth vertical displacement which vanishes along the axis and
has sufficiently small vertical derivative at a point extends near that
point to a compactly supported diffeomorphism. Subspaces respected by the
germ are respected by the extension. -/
theorem exists_supported_height_germ_extension_threshold :
    ∃ ε > (0 : ℝ), ∀ (u : ℝ × V → V) {O : Set (ℝ × V)}, IsOpen O →
      ∀ {m : ℝ}, (m, (0 : V)) ∈ O → ContDiffOn ℝ ∞ u O →
      (∀ᶠ t in 𝓝 m, u (t, 0) = 0) → ‖fderiv ℝ (fun w : V => u (m, w)) 0‖ < ε →
      ∀ L : Submodule ℝ V, (∀ z ∈ O, z.2 ∈ L → u z ∈ L) →
        HasSupportedHeightGermExtension O m L (fun z => (z.1, z.2 + u z)) := by
  obtain ⟨ψ, hOut, C, hC, hψD⟩ := exists_unit_bump_with_bounded_derivative (V := V)
  have hψ : ContDiff ℝ ∞ (ψ : V → ℝ) := ψ.contDiff
  let ε := 1 / (4 * (1 + C))
  have hε : 0 < ε := div_pos one_pos (mul_pos (by norm_num) (by linarith))
  have hEst : ε + (C * ε) = 1 / 4 := by
    dsimp [ε]
    have h : (1 + C) ≠ 0 := by linarith
    field_simp [h]
  refine ⟨ε, hε, ?_⟩
  intro u O hO m hm hu hZero hDZero L hL
  let I := ContinuousLinearMap.inr ℝ ℝ V
  let D (z : ℝ × V) := (fderiv ℝ u z).comp I
  have hD (t : ℝ) (w : V) (hz : (t, w) ∈ O) : fderiv ℝ (fun y : V => u (t, y)) w = D (t, w) := by
    have hAt := (hu.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hIncl : HasFDerivAt (fun y : V => (t, y)) I w := by
      simpa only [I, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
        ((I.hasFDerivAt (x := w)).const_add (t, (0 : V)))
    exact (hAt.hasFDerivAt.comp w hIncl).fderiv
  have hDCont : ContinuousAt D (m, 0) :=
    ((hu.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds hm)).clm_comp continuousAt_const
  have hDm : ‖D (m, 0)‖ < ε := by rw [← hD m 0 hm]; exact hDZero
  have hEv : ∀ᶠ z in 𝓝 (m, (0 : V)), z ∈ O ∧ ‖D z‖ < ε ∧ u (z.1, 0) = 0 := by
    have hNear := hDCont.norm.eventually (Iio_mem_nhds hDm)
    have hP : Tendsto (Prod.fst : ℝ × V → ℝ) (𝓝 (m, 0)) (𝓝 m) := continuous_fst.continuousAt
    exact (hO.eventually_mem hm).and (hNear.and (hP.eventually hZero))
  obtain ⟨ρ, hρ, hGood⟩ := Metric.mem_nhds_iff.mp hEv
  let r := ρ / 2
  have hr : 0 < r := half_pos hρ
  let S := closedBall m r ×ˢ closedBall (0 : V) r
  have hS (z : ℝ × V) (hz : z ∈ S) : z ∈ O ∧ ‖D z‖ < ε ∧ u (z.1, 0) = 0 := by
    apply hGood
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (hz.1.trans_lt (half_lt_self hρ)) (hz.2.trans_lt (half_lt_self hρ))
  have hSC : IsClosed S := isClosed_closedBall.prod isClosed_closedBall
  let θ : ContDiffBump m := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hθ : ContDiff ℝ ∞ (θ : ℝ → ℝ) := θ.contDiff
  let M := r⁻¹ • ContinuousLinearMap.id ℝ V
  have hM (v : V) : M v = r⁻¹ • v := rfl
  let ψr (v : V) := ψ (M v)
  have hψr : ContDiff ℝ ∞ ψr := hψ.comp M.contDiff
  let U (z : ℝ × V) := (θ z.1 * ψr z.2) • u z
  have hOff (z : ℝ × V) (hz : z ∉ S) : U z = 0 := by
    by_cases ht : z.1 ∈ closedBall m r
    · have hw : r < ‖z.2‖ := lt_of_not_ge fun hw => hz ⟨ht, mem_closedBall_zero_iff.mpr hw⟩
      have hψr₀ : ψr z.2 = 0 := by
        apply ψ.zero_of_le_dist
        rw [hOut, dist_zero_right, hM, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          inv_mul_eq_div, one_le_div hr]
        exact hw.le
      simp [U, hψr₀]
    · have hθ₀ : θ z.1 = 0 := θ.zero_of_le_dist (le_of_not_ge fun h => ht h)
      simp [U, hθ₀]
  have hUSmooth : ContDiff ℝ ∞ U := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ S
    · exact (((hθ.comp contDiff_fst).mul (hψr.comp contDiff_snd)).contDiffAt.smul
        (hu.contDiffAt (hO.mem_nhds (hS z hz).1)))
    · apply contDiffAt_const.congr_of_eventuallyEq
      exact (hSC.isOpen_compl.eventually_mem hz).mono fun z hz => hOff z hz
  have hUBound (t : ℝ) (w : V) : ‖fderiv ℝ (fun y : V => U (t, y)) w‖₊ ≤ (1 / 2 : ℝ≥0) := by
    by_cases hz : (t, w) ∈ S
    · have hF (v : V) (hv : v ∈ closedBall (0 : V) r) :
          DifferentiableAt ℝ (fun y : V => u (t, y)) v := by
        exact ((hu.contDiffAt (hO.mem_nhds (hS (t, v) ⟨hz.1, hv⟩).1)).comp v
          (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
      have hDer (v : V) (hv : v ∈ closedBall (0 : V) r) :
          ‖fderiv ℝ (fun y : V => u (t, y)) v‖ ≤ ε := by
        rw [hD t v (hS (t, v) ⟨hz.1, hv⟩).1]
        exact (hS (t, v) ⟨hz.1, hv⟩).2.1.le
      have hNorm : ‖u (t, w)‖ ≤ ε * ‖w‖ := by
        have he := (convex_closedBall (0 : V) r).norm_image_sub_le_of_norm_fderiv_le hF hDer
          (mem_closedBall_self hr.le) hz.2
        simpa [(hS (t, w) hz).2.2] using he
      have hSmall : ‖u (t, w)‖ ≤ ε * r :=
        hNorm.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz.2) hε.le)
      let Dψ := (fderiv ℝ ψ (M w)).comp M
      have hψrD : HasFDerivAt ψr Dψ w :=
        ((hψ.differentiable (by simp) (M w)).hasFDerivAt.comp w (M.hasFDerivAt))
      let Du := fderiv ℝ (fun y : V => u (t, y)) w
      have he : (fun y : V => U (t, y)) = θ t • (ψr • fun y => u (t, y)) := by
        funext y
        change (θ t * ψr y) • u (t, y) = θ t • (ψr y • u (t, y))
        exact mul_smul _ _ _
      have hFull : fderiv ℝ (fun y : V => U (t, y)) w =
          θ t • (ψr w • Du + Dψ.smulRight (u (t, w))) := by
        rw [he]
        exact ((hψrD.smul (hF w hz.2).hasFDerivAt).const_smul (θ t)).fderiv
      change ‖fderiv ℝ (fun y : V => U (t, y)) w‖ ≤ (1 / 2 : ℝ)
      rw [hFull]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => ?_)
      have hDuv : ‖Du v‖ ≤ ε * ‖v‖ :=
        (Du.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hDer w hz.2) (norm_nonneg _))
      have hDv : ‖Dψ v‖ ≤ C * r⁻¹ * ‖v‖ := by
        change ‖fderiv ℝ ψ (M w) (M v)‖ ≤ _
        refine ((fderiv ℝ ψ (M w)).le_opNorm (M v)).trans ?_
        rw [hM v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_assoc]
        exact mul_le_mul_of_nonneg_right (hψD _) (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg _))
      have hθN : ‖θ t‖ ≤ 1 := by
        rw [Real.norm_of_nonneg θ.nonneg]
        exact θ.le_one
      have hψN : ‖ψr w‖ ≤ 1 := by
        change ‖ψ (M w)‖ ≤ 1
        rw [Real.norm_of_nonneg ψ.nonneg]
        exact ψ.le_one
      change ‖(θ t) • ((ψr w) • Du v + Dψ v • u (t, w))‖ ≤ (1 / 2 : ℝ) * ‖v‖
      rw [norm_smul]
      calc
        ‖θ t‖ * ‖ψr w • Du v + Dψ v • u (t, w)‖ ≤
            ‖ψr w • Du v‖ + ‖Dψ v • u (t, w)‖ :=
          (mul_le_of_le_one_left (norm_nonneg _) hθN).trans (norm_add_le _ _)
        _ ≤ ε * ‖v‖ + (C * r⁻¹ * ‖v‖) * (ε * r) := by
          simp only [norm_smul]
          exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hψN).trans hDuv)
            (mul_le_mul hDv hSmall (norm_nonneg _) (by positivity))
        _ = (ε + C * ε) * ‖v‖ := by field_simp [hr.ne']
        _ ≤ (1 / 2 : ℝ) * ‖v‖ := by rw [hEst]; gcongr; norm_num
    · have hEq : (fun y : V => U (t, y)) =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
          (hSC.isOpen_compl.eventually_mem hz)] with y hy
        exact hOff (t, y) hy
      rw [hEq.fderiv_eq]
      simp
  obtain ⟨T, hT, hTi, hTs, hTis, hEval⟩ := exists_small_vertical_diffeomorphism U hUSmooth
    (show (1 / 2 : ℝ≥0) < 1 by norm_num) hUBound
  refine ⟨S, T, (isCompact_closedBall _ _).prod (isCompact_closedBall _ _), fun z hz => (hS z hz).1,
    hT, hTi, hTs, hTis, ?_, ?_, fun z => by rw [hEval], ?_, ?_⟩
  · intro z hz
    rw [hEval, hOff z hz, add_zero, Prod.mk.eta]; rfl
  · have hP : Tendsto (Prod.fst : ℝ × V → ℝ) (𝓝 (m, 0)) (𝓝 m) := continuous_fst.continuousAt
    have hA : ∀ᶠ z : ℝ × V in 𝓝 (m, 0), θ z.1 = 1 :=
      hP.eventually (θ.eventuallyEq_one : ∀ᶠ t in 𝓝 m, θ t = 1)
    have hB : Tendsto (fun z : ℝ × V => M z.2) (𝓝 (m, 0)) (𝓝 0) := by
      have hSnd : Tendsto (Prod.snd : ℝ × V → V) (𝓝 (m, 0)) (𝓝 0) := continuous_snd.continuousAt
      simpa only [map_zero, Function.comp_def] using ((M.continuous.continuousAt (x := (0 : V))).tendsto.comp hSnd)
    filter_upwards [hA, hB.eventually (ψ.eventuallyEq_one : ∀ᶠ w in 𝓝 (0 : V), ψ w = 1)] with z hz₁ hz₂
    change ψ (M z.2) = 1 at hz₂
    rw [hEval, show U z = u z by change (θ z.1 * ψ (M z.2)) • u z = u z; rw [hz₁, hz₂, mul_one, one_smul]]
  · intro t
    rw [hEval]
    by_cases ht : (t, (0 : V)) ∈ S
    · simp [U, (hS _ ht).2.2]
    · simp [hOff _ ht]
  · intro z
    rw [hEval]
    exact add_mem_submodule_iff_of_small_displacement (show (1 / 2 : ℝ≥0) < 1 by norm_num)
      (lipschitzWith_of_nnNorm_fderiv_le
        ((hUSmooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) (hUBound z.1))
      L (fun w hw => by
        change U (z.1, w) ∈ L
        by_cases hsz : (z.1, w) ∈ S
        · exact L.smul_mem _ (hL (z.1, w) (hS _ hsz).1 hw)
        · rw [hOff _ hsz]
          exact L.zero_mem) z.2

/-- The normalized case of extension of a height-preserving germ. -/
theorem exists_supported_nearIdentity_height_diffeomorphism
    (u : ℝ × V → V) {O : Set (ℝ × V)} (hO : IsOpen O) {m : ℝ} (hm : (m, (0 : V)) ∈ O)
    (hu : ContDiffOn ℝ ∞ u O) (hZero : ∀ᶠ t in 𝓝 m, u (t, 0) = 0)
    (hDZero : fderiv ℝ (fun w : V => u (m, w)) 0 = 0)
    (L : Submodule ℝ V) (hL : ∀ z ∈ O, z.2 ∈ L → u z ∈ L) :
    HasSupportedHeightGermExtension O m L (fun z => (z.1, z.2 + u z)) := by
  obtain ⟨ε, hε, hApply⟩ := exists_supported_height_germ_extension_threshold (V := V)
  exact hApply u hO hm hu hZero (by rwa [hDZero, norm_zero]) L hL

end

end Uniruledness.AbelianCover
