import Uniruledness.AbelianCover.CompactLocalDiffeomorphNeighborhood
import Uniruledness.AbelianCover.ZeroSectionLocalDiffeomorph
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! Interpolation between tube coordinate systems over the
same height interval, with a common smooth inverse near the
compact central segment. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev J := (Model ℝ).prod (Model V)

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A fiberwise coordinate transition fixing the central
segment can be interpolated with the identity as long as the
interpolated normal differential is invertible there. -/
theorem exists_height_preserving_chart_interpolation
    (F : ℝ × V → V) {U : Set (ℝ × V)} (hU : IsOpen U)
    (hF : ContMDiffOn (J (V := V)) (Model V) ∞ F U) {K : Set ℝ} (hK : IsCompact K)
    (hKU : K ×ˢ ({0} : Set V) ⊆ U)
    (hZero : ∀ t ∈ K, ∀ᶠ s in 𝓝 t, F (s, 0) = 0)
    (α : ℝ → ℝ) (hα : ContDiff ℝ ∞ α)
    (hNormal : ∀ t ∈ K, Injective (fun v : V =>
      (1 - α t) • v + α t • fderiv ℝ (fun w : V => F (t, w)) 0 v)) :
    ∃ (r : ℝ) (W : Set ℝ) (T : OpenPartialHomeomorph (ℝ × V) (ℝ × V)),
      0 < r ∧ IsOpen W ∧ K ⊆ W ∧ T.source = W ×ˢ ball 0 r ∧ T.source ⊆ U ∧
      ContMDiffOn (J (V := V)) (J (V := V)) ∞ T T.source ∧
      ContMDiffOn (J (V := V)) (J (V := V)) ∞ T.symm T.target ∧
      (∀ z, T z = (z.1, (1 - α z.1) • z.2 + α z.1 • F z)) ∧
      ∀ z ∈ T.target, (T.symm z).1 = z.1 := by
  let G (z : ℝ × V) : ℝ × V := (z.1, (1 - α z.1) • z.2 + α z.1 • F z)
  let C := K ×ˢ ({0} : Set V)
  have hC : IsCompact C := hK.prod isCompact_singleton
  have hα' : ContMDiff (J (V := V)) (Model ℝ) ∞ (fun z : ℝ × V => α z.1) :=
    hα.contMDiff.comp contMDiff_fst
  have hAffine : ContDiff ℝ ∞ (fun s : ℝ => 1 - s) := contDiff_const.sub contDiff_id
  have hCoeff : ContMDiffOn (J (V := V)) (Model ℝ) ∞ (fun z => 1 - α z.1) U :=
    (hAffine.contMDiff.comp hα').contMDiffOn
  have hSm : ContMDiffOn (J (V := V)) (J (V := V)) ∞ G U :=
    contMDiff_fst.contMDiffOn.prodMk
      ((hCoeff.smul contMDiff_snd.contMDiffOn).add
        (hα'.contMDiffOn.smul hF))
  have hFix (t : ℝ) (ht : t ∈ K) : ∀ᶠ s in 𝓝 t, G (s, 0) = (s, 0) := by
    filter_upwards [hZero t ht] with s hs
    simp [G, hs]
  have hInj : InjOn G C := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩ ⟨s, w⟩ ⟨hs, hw⟩ h
    change v = 0 at hv
    change w = 0 at hw
    subst v w
    have hT := congrArg (Prod.fst : ℝ × V → ℝ) h
    exact Prod.ext hT rfl
  have hLoc : IsLocalDiffeomorphOn (J (V := V)) (J (V := V)) ∞ G C := by
    rintro ⟨⟨t, v⟩, ht, hv⟩
    change v = 0 at hv
    subst v
    apply isLocalDiffeomorphAt_fixedZeroSection_of_vertical G t hU
      (hKU ⟨ht, mem_singleton _⟩) hSm (hFix t ht)
    rw [mfderiv_eq_fderiv]
    have hIncl : ContMDiff (Model V) (J (V := V)) ∞ (fun w : V => (t, w)) :=
      contMDiff_const.prodMk contMDiff_id
    have hSmoothAt : ContMDiffAt (Model V) (Model V) ∞ (fun w : V => F (t, w)) 0 :=
      (hF.contMDiffAt (hU.mem_nhds (hKU ⟨ht, mem_singleton _⟩))).comp 0 hIncl.contMDiffAt
    have hDiffF := hSmoothAt.contDiffAt.differentiableAt (by simp)
    have hDeriv :
        HasFDerivAt (fun v : V => (G (t, v)).2)
          ((1 - α t) • ContinuousLinearMap.id ℝ V +
            α t • fderiv ℝ (fun w : V => F (t, w)) 0) 0 :=
      (((hasFDerivAt_id (𝕜 := ℝ) (0 : V)).const_smul (1 - α t)).add
        (hDiffF.hasFDerivAt.const_smul (α t)))
    rw [hDeriv.fderiv]
    exact hNormal t ht
  obtain ⟨T₀, hCS, hSU, _, hTEq, hT, hTi⟩ :=
    exists_openPartialHomeomorph_near_compact (J (V := V)) (J (V := V))
      G hC hU hKU hInj hLoc
  obtain ⟨W, B, hW, hB, hKW, h₀B, hWB⟩ :=
    generalized_tube_lemma hK isCompact_singleton T₀.open_source hCS
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (h₀B (mem_singleton (0 : V))))
  let O := W ×ˢ ball (0 : V) r
  let T := T₀.restrOpen O (hW.prod isOpen_ball)
  have hO : O ⊆ T₀.source := (prod_mono Subset.rfl hrB).trans hWB
  have hTS : T.source = O := inter_eq_right.mpr hO
  refine ⟨r, W, T, hr, hW, hKW, hTS, inter_subset_left.trans hSU,
    hT.mono inter_subset_left, hTi.mono inter_subset_left, congrFun hTEq, ?_⟩
  intro z hz
  have he := congrArg Prod.fst (T.right_inv hz)
  change (T₀ (T.symm z)).1 = z.1 at he
  rwa [hTEq] at he

end

end Uniruledness.AbelianCover
