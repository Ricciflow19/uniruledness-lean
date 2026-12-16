import Uniruledness.AbelianCover.OneEndHeightTubeAlignment
import Uniruledness.AbelianCover.CompactOrbitChartGluing

/-! A regular height tube along a compact orbit segment
can match a prescribed chart germ at one interface. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D Z M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [TopologicalSpace M] [ChartedSpace D M] [T2Space M]

private abbrev Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)
private abbrev J := (Model ℝ).prod (Model Z)

set_option maxHeartbeats 5900000 in
/-- Match a prescribed height chart near one parameter of
a regular tube. A fixed transverse change of frame near the
rest of the compact segment preserves its height axis. -/
theorem exists_regular_height_tube_matching_one_interface
    (f : M → ℝ) (C B : OpenPartialHomeomorph (ℝ × Z) M)
    (hC : ContMDiffOn (J (Z := Z)) (Model D) ∞ C C.source)
    (hCi : ContMDiffOn (Model D) (J (Z := Z)) ∞ C.symm C.target)
    (hB : ContMDiffOn (J (Z := Z)) (Model D) ∞ B B.source)
    (hBi : ContMDiffOn (Model D) (J (Z := Z)) ∞ B.symm B.target)
    (hHeightC : ∀ z ∈ C.source, f (C z) = z.1)
    (hHeightB : ∀ z ∈ B.source, f (B z) = z.1)
    {K : Set ℝ} (hK : IsCompact K) (hCK : ∀ t ∈ K, (t, 0) ∈ C.source)
    {b : ℝ} (hb : b ∈ K)
    (hCenter : ∀ᶠ t in 𝓝 b, (t, (0 : Z)) ∈ C.source ∧ (t, 0) ∈ B.source ∧ C (t, 0) = B (t, 0)) :
    ∃ (r : ℝ) (U : Set ℝ) (T : OpenPartialHomeomorph (ℝ × Z) M),
      0 < r ∧ IsOpen U ∧ K ⊆ U ∧ T.source = U ×ˢ ball 0 r ∧
      ContMDiffOn (J (Z := Z)) (Model D) ∞ T T.source ∧
      ContMDiffOn (Model D) (J (Z := Z)) ∞ T.symm T.target ∧
      (∀ z ∈ T.source, f (T z) = z.1) ∧ (∀ t ∈ K, T (t, 0) = C (t, 0)) ∧
      (T : ℝ × Z → M) =ᶠ[𝓝 (b, 0)] B := by
  obtain ⟨A, δ, hδ, hInterpolate⟩ :=
    exists_switchable_height_tube_alignment f C B hC hCi hB hBi hHeightC hHeightB b hCenter
  let α (t : ℝ) := Real.smoothTransition ((t - b) ^ 2 / ((δ / 2) ^ 2) - 1)
  have hα : ContDiff ℝ ∞ α :=
    Real.smoothTransition.contDiff.comp
      ((((contDiff_id.sub contDiff_const).pow 2).div_const _).sub contDiff_const)
  have hαRange (t : ℝ) : α t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hden : 0 < (δ / 2) ^ 2 := sq_pos_of_pos (half_pos hδ)
  have hα₀ (t : ℝ) (ht : |t - b| ≤ δ / 2) : α t = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    apply sub_nonpos.mpr
    apply (div_le_one hden).2
    exact sq_le_sq.mpr (by simpa [abs_of_pos (half_pos hδ)] using ht)
  have hα₁ (t : ℝ) (ht : 3 * δ / 4 < |t - b|) : α t = 1 := by
    apply Real.smoothTransition.one_of_one_le
    have hSq : (3 * δ / 4) ^ 2 < (t - b) ^ 2 := by
      apply sq_lt_sq.mpr
      rwa [abs_of_nonneg (by positivity : 0 ≤ 3 * δ / 4)]
    apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ hden).2
    nlinarith [sq_pos_of_pos hδ]
  obtain ⟨ρ, O, S, hρ, _, hOS, hSrc, hS, hSi, hHeightS, hMidS, hEnds⟩ :=
    hInterpolate α hα hαRange
  let P := ((Homeomorph.refl ℝ).prodCongr A.symm.toHomeomorph).toOpenPartialHomeomorph
  let R := P.trans C
  have hP : ContMDiff (J (Z := Z)) (J (Z := Z)) ∞ P :=
    contMDiff_fst.prodMk (A.symm.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_snd)
  have hPi : ContMDiff (J (Z := Z)) (J (Z := Z)) ∞ P.symm :=
    contMDiff_fst.prodMk (A.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_snd)
  have hR : ContMDiffOn (J (Z := Z)) (Model D) ∞ R R.source :=
    hC.comp hP.contMDiffOn inter_subset_right
  have hRi : ContMDiffOn (Model D) (J (Z := Z)) ∞ R.symm R.target :=
    hPi.comp_contMDiffOn (hCi.mono inter_subset_left)
  have hRHeight (z : ℝ × Z) (hz : z ∈ R.source) : f (R z) = z.1 := hHeightC _ hz.2
  let V₀ := S.source ∩ {z : ℝ × Z | |z.1 - b| < δ}
  let V₁ := R.source ∩ {z : ℝ × Z | 3 * δ / 4 < |z.1 - b|}
  let F : Bool → OpenPartialHomeomorph (ℝ × Z) M
    | false => S
    | true => R
  let V : Bool → Set (ℝ × Z)
    | false => V₀
    | true => V₁
  have hV (j : Bool) : IsOpen (V j) := by
    cases j
    · exact S.open_source.inter (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const)
    · exact R.open_source.inter (isOpen_lt continuous_const (continuous_fst.sub continuous_const).abs)
  have hSub (j : Bool) : V j ⊆ (F j).source := by cases j <;> exact inter_subset_left
  have hFS (j : Bool) : ContMDiffOn (J (Z := Z)) (Model D) ∞ (F j) (F j).source := by
    cases j
    · exact hS
    · exact hR
  have hFSi (j : Bool) : ContMDiffOn (Model D) (J (Z := Z)) ∞ (F j).symm (F j).target := by
    cases j
    · exact hSi
    · exact hRi
  have hCompat : EqOn S R (V₀ ∩ V₁) :=
    fun z hz => (hEnds z hz.1.1).2 (hα₁ z.1 hz.2.2)
  have hPairs (i j : Bool) : EqOn (F i) (F j) (V i ∩ V j) := by
    cases i <;> cases j
    · exact fun _ _ => rfl
    · exact hCompat
    · exact fun z hz => (hCompat ⟨hz.2, hz.1⟩).symm
    · exact fun _ _ => rfl
  have hInterval (t : ℝ) (ht : |t - b| < δ) : t ∈ Icc (b - δ) (b + δ) := by
    have ha := abs_lt.mp ht
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hCover (t : ℝ) (ht : t ∈ K) : ∃ j, (t, (0 : Z)) ∈ V j := by
    by_cases hNear : |t - b| < δ
    · exact ⟨false, hSrc.symm ▸ ⟨hOS (hInterval t hNear), mem_ball_self hρ⟩, hNear⟩
    · have hRk : (t, (0 : Z)) ∈ R.source := by
        refine ⟨mem_univ _, ?_⟩
        change (t, A.symm 0) ∈ C.source
        rw [map_zero]
        exact hCK t ht
      exact ⟨true, hRk, (by linarith : 3 * δ / 4 < δ).trans_le (le_of_not_gt hNear)⟩
  have hCenter' (j : Bool) (t : ℝ) (_ : t ∈ K) (hz : (t, 0) ∈ V j) : F j (t, 0) = C (t, 0) := by
    cases j
    · exact hMidS t (hInterval t hz.2)
    · change C (t, A.symm 0) = C (t, 0)
      rw [map_zero]
  have hInj : InjOn (fun t : ℝ => C (t, (0 : Z))) K := by
    intro a ha d hd he
    exact (hHeightC _ (hCK a ha)).symm.trans ((congrArg f he).trans (hHeightC _ (hCK d hd)))
  obtain ⟨r, U, T, hr, hU, hKU, hTS, hUnion, hT, hTi, htC, hPatch⟩ :=
    exists_glued_chart_along_compact_orbit_of_model (J (Z := Z)) F V hV hSub hFS hFSi
      hPairs hK _ hInj hCover hCenter'
  refine ⟨r, U, T, hr, hU, hKU, hTS, hT, hTi, ?_, htC, ?_⟩
  · intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hUnion hz)
    rw [hPatch j ⟨hz, hj⟩]
    cases j
    · exact hHeightS z (hSub false hj)
    · exact hRHeight z (hSub true hj)
  · have hAtT : (b, (0 : Z)) ∈ T.source := hTS.symm ▸ ⟨hKU hb, mem_ball_self hr⟩
    have hAtS : (b, (0 : Z)) ∈ V₀ := by
      have hh : |b - b| < δ := by simpa using hδ
      exact ⟨hSrc.symm ▸ ⟨hOS (hInterval b hh), mem_ball_self hρ⟩, hh⟩
    have hNear : ∀ᶠ z : ℝ × Z in 𝓝 (b, 0), |z.1 - b| ≤ δ / 2 :=
      ((isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).eventually_mem
        (show |(b, (0 : Z)).1 - b| < δ / 2 by simpa using half_pos hδ)).mono
        (fun _ hz => hz.le)
    filter_upwards [T.open_source.eventually_mem hAtT, (hV false).eventually_mem hAtS, hNear] with z hz hv hn
    exact (hPatch false ⟨hz, hv⟩).trans ((hEnds z hv.1).1 (hα₀ z.1 hn))

end

end Uniruledness.AbelianCover
