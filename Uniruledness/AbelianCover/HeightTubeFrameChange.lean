import Uniruledness.AbelianCover.SmoothTransverseFramePath
import Uniruledness.AbelianCover.HeightTubeNormalDerivative

/-! A smooth path of invertible transverse frames defines
a smooth height-preserving change of coordinates near a
compact central segment. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev J := (Model ℝ).prod (Model V)

/-- Two transverse frames with compatible orientations can
be joined by a smooth invertible family, stationary at
either end. -/
theorem exists_smooth_transverse_frame_alignment
    (hDim : 1 < Module.finrank ℝ V) (A B : V ≃L[ℝ] V)
    (hOrientation : 0 < (A.symm.trans B).toLinearMap.det) :
    ∃ L : ℝ → V →L[ℝ] V, ContDiff ℝ ∞ L ∧ (∀ t, (L t).IsInvertible) ∧
      (∀ t ≤ 0, L t = A.toContinuousLinearMap) ∧ ∀ t ≥ 1, L t = B.toContinuousLinearMap := by
  let C := A.symm.trans B
  obtain ⟨L, hL, hInv, hL₀, hL₁⟩ :=
    exists_smooth_positive_transverse_frame_path hDim C.toContinuousLinearMap hOrientation
  refine ⟨fun t => (L t).comp A.toContinuousLinearMap, hL.clm_comp contDiff_const, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨D, hD⟩ := hInv t
    refine ⟨A.trans D, ?_⟩
    change D.toContinuousLinearMap.comp A.toContinuousLinearMap =
      (L t).comp A.toContinuousLinearMap
    rw [hD]
  · intro t ht
    change (L t).comp A.toContinuousLinearMap = A.toContinuousLinearMap
    rw [hL₀ t ht, ContinuousLinearMap.id_comp]
  · intro t ht
    change (L t).comp A.toContinuousLinearMap = B.toContinuousLinearMap
    rw [hL₁ t ht]
    apply ContinuousLinearMap.ext
    intro z
    exact congrArg B (A.symm_apply_apply z)

set_option maxHeartbeats 4100000 in
/-- A smooth family of invertible transverse linear maps
induces an invertible chart change along a compact height
segment with a uniform source radius. -/
theorem exists_height_tube_frame_change
    (L : ℝ → V →L[ℝ] V) (hL : ContDiff ℝ ∞ L)
    {K : Set ℝ} (hK : IsCompact K) (hInv : ∀ t ∈ K, (L t).IsInvertible) :
    ∃ (r : ℝ) (U : Set ℝ) (T : OpenPartialHomeomorph (ℝ × V) (ℝ × V)),
      0 < r ∧ IsOpen U ∧ K ⊆ U ∧ T.source = U ×ˢ ball 0 r ∧
      ContMDiffOn (J (V := V)) (J (V := V)) ∞ T T.source ∧
      ContMDiffOn (J (V := V)) (J (V := V)) ∞ T.symm T.target ∧
      ∀ z, T z = (z.1, L z.1 z.2) := by
  let F (z : ℝ × V) := (z.1, L z.1 z.2)
  let C := K ×ˢ ({0} : Set V)
  have hC : IsCompact C := hK.prod isCompact_singleton
  have hSm : ContMDiff (J (V := V)) (J (V := V)) ∞ F :=
    contMDiff_fst.prodMk ((hL.contMDiff.comp contMDiff_fst).clm_apply contMDiff_snd)
  have hZero (t : ℝ) : F (t, 0) = (t, 0) := by simp [F]
  have hInj : InjOn F C := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩ ⟨s, w⟩ ⟨hs, hw⟩ h
    change v = 0 at hv
    change w = 0 at hw
    subst v w
    rw [hZero t, hZero s] at h
    exact h
  have hLoc : IsLocalDiffeomorphOn (J (V := V)) (J (V := V)) ∞ F C := by
    rintro ⟨⟨t, v⟩, ht, hv⟩
    change v = 0 at hv
    subst v
    apply isLocalDiffeomorphAt_fixedZeroSection_of_vertical F t isOpen_univ
      (mem_univ _) hSm.contMDiffOn (Filter.Eventually.of_forall hZero)
    rw [mfderiv_eq_fderiv]
    change Injective (fderiv ℝ (L t) 0)
    rw [(L t).fderiv]
    obtain ⟨A, hA⟩ := hInv t ht
    rw [← hA]
    exact A.injective
  obtain ⟨T₀, hCS, _, _, hTF, hT, hTi⟩ :=
    exists_openPartialHomeomorph_near_compact (J (V := V)) (J (V := V))
      F hC isOpen_univ (subset_univ C) hInj hLoc
  obtain ⟨U, B, hU, hB, hKU, h₀B, hUB⟩ :=
    generalized_tube_lemma hK isCompact_singleton T₀.open_source hCS
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (h₀B (mem_singleton (0 : V))))
  let O := U ×ˢ ball (0 : V) r
  let T := T₀.restrOpen O (hU.prod isOpen_ball)
  have hO : O ⊆ T₀.source := (prod_mono Subset.rfl hrB).trans hUB
  exact ⟨r, U, T, hr, hU, hKU, inter_eq_right.mpr hO,
    hT.mono inter_subset_left, hTi.mono inter_subset_left, congrFun hTF⟩

end

end Uniruledness.AbelianCover
