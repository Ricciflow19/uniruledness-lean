import Uniruledness.AbelianCover.CompactAmbientTransversality
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Two distinct points of a compact smooth manifold can
be moved independently to sufficiently nearby points by
one time-preserving smooth isotopy. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {F M : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [T2Space M] [CompactSpace M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 8500000 in
/-- A compact smooth manifold admits one smooth isotopy
moving two specified distinct points independently
within prescribed sufficiently small neighborhoods. -/
theorem exists_smooth_isotopy_moving_two_nearby_points
    (p q : M) (hpq : p ≠ q) :
    ∃ (U V : Set M), IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧
      ∀ p' ∈ U, ∀ q' ∈ V,
        ∃ S : OpenPartialHomeomorph (M × ℝ) (M × ℝ),
          S.source = (univ : Set M) ×ˢ Ioo (-1 : ℝ) 2 ∧ S.target = S.source ∧
          ContMDiffOn ((Model F).prod R) ((Model F).prod R) ∞ S S.source ∧
          ContMDiffOn ((Model F).prod R) ((Model F).prod R) ∞ S.symm S.target ∧
          (∀ z ∈ S.source, (S z).2 = z.2) ∧ (∀ x, S (x, 0) = (x, 0)) ∧
          (S (p, 1)).1 = p' ∧ (S (q, 1)).1 = q' := by
  let : Nonempty M := ⟨p⟩
  obtain ⟨n, e, T, r, he, _, hT, hRange, hr, hRet, _⟩ :=
    exists_euclidean_submersive_retraction_of_compact_manifold (F := F) (M := M)
  let E := EuclideanSpace ℝ (Fin n)
  let P := E × E
  obtain ⟨χ, hχ₀, hχ₁, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (Model F)
    (isClosed_singleton (x := q)) (isClosed_singleton (x := p)) (by simpa [ne_comm] using hpq) (n := ⊤)
  have hχp : χ p = 1 := hχ₁.self_of_nhdsSet p (mem_singleton _)
  have hχq : χ q = 0 := hχ₀.self_of_nhdsSet q (mem_singleton _)
  let A (z : M × P) := e z.1 + χ z.1 • z.2.1 + (1 - χ z.1) • z.2.2
  have hA : ContMDiff ((Model F).prod (Model P)) (Model E) ∞ A :=
    ((he.comp contMDiff_fst).add ((χ.contMDiff.comp contMDiff_fst).smul
      (contDiff_fst.contMDiff.comp contMDiff_snd))).add
        ((contMDiff_const.sub (χ.contMDiff.comp contMDiff_fst)).smul
          (contDiff_snd.contMDiff.comp contMDiff_snd))
  let K := A ⁻¹' T
  let G := r ∘ A
  have hK : IsOpen K := hT.preimage hA.continuous
  have hK₀ (x : M) : (x, (0 : P)) ∈ K := by
    change A (x, 0) ∈ T
    simpa only [A, Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero] using hRange (mem_range_self x)
  have hG : ContMDiffOn ((Model F).prod (Model P)) (Model F) ∞ G K :=
    hr.comp hA.contMDiffOn (fun _ hz => hz)
  have hG₀ (x : M) : G (x, 0) = x := by
    simpa only [G, Function.comp_apply, A, Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero] using hRet x
  obtain ⟨C, H, hC, hC₀, hSrc, hTgt, _, hH, hHi, hEq⟩ :=
    exists_compact_smooth_diffeomorph_family G hK hK₀ hG hG₀
  have hIn (x : M) {a : P} (ha : a ∈ C) : (x, a) ∈ H.source :=
    hSrc.symm ▸ ⟨mem_univ _, ha⟩
  have hKeep (z : M × P) (hz : z ∈ H.source) : (H z).2 = z.2 := by
    have h : (H z).2 = (G z, z.2).2 := congrArg Prod.snd (hEq z hz)
    exact h
  obtain ⟨δ, hδ, hδC⟩ := Metric.mem_nhds_iff.mp (hC.mem_nhds hC₀)
  let U := {x | ‖e x - e p‖ < δ / 2}
  let V := {x | ‖e x - e q‖ < δ / 2}
  refine ⟨U, V, isOpen_lt (e.continuous.sub continuous_const).norm continuous_const,
    isOpen_lt (e.continuous.sub continuous_const).norm continuous_const, ?_, ?_, ?_⟩
  · change ‖e p - e p‖ < δ / 2
    rw [sub_self, norm_zero]
    exact half_pos hδ
  · change ‖e q - e q‖ < δ / 2
    rw [sub_self, norm_zero]
    exact half_pos hδ
  · intro p' hp' q' hq'
    let α : P := (e p' - e p, e q' - e q)
    have hα : ‖α‖ < δ / 2 := max_lt hp' hq'
    let a (t : ℝ) := t • α
    have ha : ContMDiff R (Model P) ∞ a := contMDiff_id.smul contMDiff_const
    have hSmall (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) : a t ∈ C := by
      apply hδC
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
      have ht' : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
      exact (mul_le_mul_of_nonneg_right ht' (norm_nonneg _)).trans_lt (by linarith)
    obtain ⟨S, hSSrc, hSTgt, hS, hSi, hSVal⟩ :=
      exists_time_preserving_pullback_of_parameter_family H hH hHi hKeep a ha isOpen_Ioo
        (fun x t ht => hIn x (hSmall t ht))
        (fun x t ht => hTgt.symm ▸ ⟨mem_univ _, hSmall t ht⟩)
    have hSTime (z : M × ℝ) (hz : z ∈ S.source) : (S z).2 = z.2 := by
      have h : (S z).2 = ((H (z.1, a z.2)).1, z.2).2 := congrArg Prod.snd (hSVal z hz)
      exact h
    have hAt (x : M) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) : (S (x, t)).1 = G (x, a t) := by
      have hSrc' : (x, t) ∈ S.source := hSSrc.symm ▸ ⟨mem_univ _, ht⟩
      exact (congrArg (Prod.fst : M × ℝ → M) (hSVal _ hSrc')).trans
        (congrArg (Prod.fst : M × P → M) (hEq _ (hIn x (hSmall t ht))))
    refine ⟨S, hSSrc, hSTgt.trans hSSrc.symm, hS, hSi, hSTime, ?_, ?_, ?_⟩
    · intro x
      have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
      apply Prod.ext
      · rw [hAt x 0 h0, show a 0 = 0 by simp [a], hG₀]
      · exact hSTime _ (hSSrc.symm ▸ ⟨mem_univ _, h0⟩)
    · rw [hAt p 1 (by norm_num), show a 1 = α by simp [a]]
      change r (e p + χ p • (e p' - e p) + (1 - χ p) • (e q' - e q)) = p'
      rw [hχp, one_smul, sub_self, zero_smul, add_zero, show e p + (e p' - e p) = e p' by abel, hRet]
    · rw [hAt q 1 (by norm_num), show a 1 = α by simp [a]]
      change r (e q + χ q • (e p' - e p) + (1 - χ q) • (e q' - e q)) = q'
      rw [hχq, zero_smul, add_zero, sub_zero, one_smul, show e q + (e q' - e q) = e q' by abel, hRet]

end

end Uniruledness.AbelianCover
