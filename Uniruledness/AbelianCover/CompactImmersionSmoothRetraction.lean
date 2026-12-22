import Uniruledness.AbelianCover.CompactEmbeddingNearestPoint
import Uniruledness.AbelianCover.EuclideanImmersionLocalRetraction
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! A compact embedded smooth manifold without boundary is a smooth
retract of a neighborhood in its Euclidean ambient space. The nearest
point is found locally by the implicit normal equation. -/

namespace Uniruledness.AbelianCover

open ContinuousLinearMap Filter Function InnerProductSpace Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

variable {D E M : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [CompactSpace M] [Nonempty M]

set_option maxHeartbeats 3000000 in
omit [CompactSpace M] [Nonempty M] in
private theorem immersion_chart_nearest_residual_eq_zero (e : C(M, E))
    (c : OpenPartialHomeomorph M D)
    (hc : ∀ t ∈ c.target, ContDiffAt ℝ ∞ (e ∘ c.symm) t) (q : M) (y : E)
    (hq : q ∈ c.source) (hMin : ∀ w, dist y (e q) ≤ dist y (e w)) :
    immersionNormalResidual (e ∘ c.symm) (y, c q) = 0 := by
  let f := e ∘ c.symm
  let t := c q
  have ht : t ∈ c.target := c.map_source hq
  have hf : ContDiffAt ℝ ∞ f t := hc t ht
  have hNorm (v : D) : ‖f v - y‖ = dist y (e (c.symm v)) := by
    rw [dist_comm y, dist_eq_norm]
    rfl
  have hLocal : IsLocalMin (fun w => ‖f w - y‖ ^ 2) t := by
    filter_upwards [c.open_target.eventually_mem ht] with w _
    change ‖f t - y‖ ^ 2 ≤ ‖f w - y‖ ^ 2
    rw [hNorm, hNorm, c.left_inv hq]
    exact pow_le_pow_left₀ dist_nonneg (hMin (c.symm w)) _
  let A := fderiv ℝ f t
  let v := A.adjoint (f t - y)
  have hDer := ((hf.differentiableAt (by simp)).hasFDerivAt.sub_const y).norm_sq
  have hZero := hLocal.hasFDerivAt_eq_zero hDer
  have hEval : (2 : ℝ) * ⟪f t - y, A v⟫_ℝ = 0 := by
    simpa only [A, zero_apply, smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, two_nsmul, two_mul] using DFunLike.congr_fun hZero v
  rw [← A.adjoint_inner_left] at hEval
  have hv : ⟪v, v⟫_ℝ = 0 := (mul_eq_zero.mp hEval).resolve_left two_ne_zero
  exact inner_self_eq_zero.mp hv

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The nearest-point map to a compact embedded space is smooth in
an open Euclidean chart near an interior chart point, provided the
embedding is smooth there and has injective derivative at the point. -/
theorem compactNearestPoint_smooth_in_chart
    [T2Space M] (e : C(M, E)) (hInject : Injective e)
    (c : OpenPartialHomeomorph M D) {p : M} (hp : p ∈ c.source)
    (hc : ∀ t ∈ c.target, ContDiffAt ℝ ∞ (e ∘ c.symm) t)
    (hDinj : Injective (fderiv ℝ (e ∘ c.symm) (c p))) :
    ∃ U : Set E, IsOpen U ∧ e p ∈ U ∧ ∀ y ∈ U,
      compactNearestPoint e y ∈ c.source ∧
      ContDiffAt ℝ ∞ (c ∘ compactNearestPoint e) y := by
  let r := compactNearestPoint e
  let f : D → E := e ∘ c.symm
  let R := immersionNormalResidual f
  let P := (e p, c p)
  have hp' : c p ∈ c.target := c.map_source hp
  have hf : ContDiffAt ℝ ∞ f (c p) := hc _ hp'
  have hfe : f (c p) = e p := congrArg e (c.left_inv hp)
  obtain ⟨g, _, _, _, _, hUnique⟩ := exists_smooth_local_immersion_footpoint hf hDinj
  have hUnique' : ∀ᶠ z in 𝓝 P, R z = 0 ↔ g z.1 = z.2 := by simpa only [P, hfe, R] using hUnique
  let partialDeriv (z : E × D) := (fderiv ℝ R z).comp (inr ℝ E D)
  have hPartial : (partialDeriv P).IsInvertible := by
    have h := immersionNormalResidual_partial_at_image hf
    rw [hfe] at h
    change partialDeriv P = _ at h
    rw [h]
    exact adjoint_comp_isInvertible_of_injective _ hDinj
  have hR : ContDiffAt ℝ ∞ R P := contDiffAt_immersionNormalResidual hf
  have hPartialContinuous : ContinuousAt partialDeriv P :=
    (((hR.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_comp contDiffAt_const)).continuousAt
  have hOpenInv : ∀ᶠ z in 𝓝 P, (partialDeriv z).IsInvertible :=
    hPartialContinuous.tendsto.eventually hPartial.eventually_nhds
  obtain ⟨U₁, V₁, hU₁, hpU₁, hV₁, hpV₁, hBox⟩ := mem_nhds_prod_iff'.mp (hUnique'.and hOpenInv)
  let U₀ : Set M := c.source ∩ c ⁻¹' V₁
  have hU₀ : IsOpen U₀ := c.isOpen_inter_preimage hV₁
  have hpU₀ : p ∈ U₀ := ⟨hp, hpV₁⟩
  obtain ⟨U₂, hAll, hU₂, hpU₂⟩ := _root_.mem_nhds_iff.mp
    (compact_eventually_all_nearestPoints_mem e hInject p hU₀ hpU₀)
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hpU₁, hpU₂⟩, fun y hy => ?_⟩
  have hRoot (q : M) (hq : ∀ w, dist y (e q) ≤ dist y (e w)) :
      q ∈ U₀ ∧ R (y, c q) = 0 := by
    have hq₀ := hAll hy.2 q (hq p)
    exact ⟨hq₀, immersion_chart_nearest_residual_eq_zero e c hc q y hq₀.1 hq⟩
  have hr := hRoot (r y) (fun w => compactNearestPoint_minimal e y w)
  have hrBox := hBox (show (y, c (r y)) ∈ U₁ ×ˢ V₁ from ⟨hy.1, hr.1.2⟩)
  have hUniqMin (q : M) (hq : dist y (e q) = dist y (e (r y))) : q = r y := by
    have hq' := hRoot q (fun w => hq.trans_le (compactNearestPoint_minimal e y w))
    have hqBox := hBox (show (y, c q) ∈ U₁ ×ˢ V₁ from ⟨hy.1, hq'.1.2⟩)
    exact c.injOn hq'.1.1 hr.1.1 ((hqBox.1.mp hq'.2).symm.trans (hrBox.1.mp hr.2))
  have hrC : ContinuousAt r y := compactNearestPoint_continuousAt_of_unique e y hUniqMin
  let Q := (y, c (r y))
  have hrSrc : r y ∈ c.source := hr.1.1
  have hRq : ContDiffAt ℝ ∞ R Q :=
    contDiffAt_immersionNormalResidual (hc _ (c.map_source hrSrc))
  let g' := hRq.implicitFunction (by simp) hrBox.2
  have hg' : ContDiffAt ℝ ∞ g' y := hRq.contDiffAt_implicitFunction (by simp) hrBox.2
  have hEqQ := hRq.eventually_apply_eq_iff_implicitFunction (by simp) hrBox.2
  have hRlocal : ∀ᶠ z in 𝓝 y, r z ∈ c.source := hrC.tendsto.eventually (c.open_source.eventually_mem hrSrc)
  have hcR : ContinuousAt (fun z => c (r z)) y := (c.continuousAt hrSrc).comp hrC
  have hPair : Tendsto (fun z => (z, c (r z))) (𝓝 y) (𝓝 Q) :=
    (continuousAt_id.prodMk hcR).tendsto
  have hEq : c ∘ r =ᶠ[𝓝 y] g' := by
    filter_upwards [hRlocal, hPair.eventually hEqQ] with z hz hEqz
    have hZ : R (z, c (r z)) = 0 :=
      immersion_chart_nearest_residual_eq_zero e c hc (r z) z hz (compactNearestPoint_minimal e z)
    exact (hEqz.mp (hZ.trans hr.2.symm)).symm
  exact ⟨hrSrc, hg'.congr_of_eventuallyEq hEq⟩

variable [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [CompactSpace M] [Nonempty M] in
private theorem immersion_chartMap_contDiffAt (e : M → E)
    (he : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ e) {p : M} {t : D} (ht : t ∈ (chartAt D p).target) :
    ContDiffAt ℝ ∞ (e ∘ (chartAt D p).symm) t := by
  let c := chartAt D p
  have h := (contMDiffOn_chart_symm (I := 𝓘(ℝ, D)) (n := ∞) (x := p) _ ht).contMDiffAt
    (c.open_target.mem_nhds ht)
  exact ((he _).comp t h).contDiffAt


set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every compact embedded native smooth manifold has a smooth
nearest-point retraction on an open neighborhood of its image. -/
theorem compact_immersion_nearestPoint_smooth_on_neighborhood
    [T2Space M] (e : C(M, E)) (he : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ e)
    (hInject : Injective e) (hImm : ∀ p, Injective (mvfderiv 𝓘(ℝ, D) e p)) :
    ∃ U : Set E, IsOpen U ∧ range e ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ (compactNearestPoint e) U := by
  let r := compactNearestPoint e
  have hAround (p : M) : ∃ U : Set E, IsOpen U ∧ e p ∈ U ∧
      ∀ y ∈ U, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ r y := by
    let c := chartAt D p
    let f : D → E := e ∘ c.symm
    let R := immersionNormalResidual f
    let P := (e p, c p)
    have hp : p ∈ c.source := mem_chart_source D p
    have hp' : c p ∈ c.target := c.map_source hp
    have hf : ContDiffAt ℝ ∞ f (c p) := immersion_chartMap_contDiffAt e he hp'
    have hfe : f (c p) = e p := congrArg e (c.left_inv hp)
    have hDinj : Injective (fderiv ℝ f (c p)) := by
      have hInv := isInvertible_mfderivWithin_extChartAt_symm
        ((extChartAt 𝓘(ℝ, D) p).map_source (mem_extChartAt_source p))
      have hC : (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) c.symm (c p)).IsInvertible := by
        simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
          Function.id_comp, Function.comp_id, range_id, mfderivWithin_univ] at hInv
        exact hInv
      have hC' : MDifferentiableAt 𝓘(ℝ, D) 𝓘(ℝ, D) c.symm (c p) :=
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, D)) (n := ∞) (x := p) _ hp').contMDiffAt
          (c.open_target.mem_nhds hp')).mdifferentiableAt (by simp)
      have hEq : fderiv ℝ f (c p) =
          (mvfderiv 𝓘(ℝ, D) e p).comp (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) c.symm (c p)) := by
        ext v
        have h := mvfderiv_comp_apply_of_eq (c p) ((he p).mdifferentiableAt (by simp)) hC' (c.left_inv hp)
          (show TangentSpace 𝓘(ℝ, D) (c p) from v)
        rw [mvfderiv_eq_fderiv] at h
        exact h
      rw [hEq]
      exact (hImm p).comp hC.injective
    obtain ⟨U, hU, hAt, hSmooth⟩ := compactNearestPoint_smooth_in_chart e hInject c hp
      (fun _ ht => immersion_chartMap_contDiffAt e he ht) hDinj
    refine ⟨U, hU, hAt, fun y hy => ?_⟩
    obtain ⟨hrSrc, hCoord⟩ := hSmooth y hy
    have hN : ∀ᶠ z in 𝓝 y, r z ∈ c.source :=
      (hU.eventually_mem hy).mono fun z hz => (hSmooth z hz).1
    have hEq : r =ᶠ[𝓝 y] c.symm ∘ (c ∘ r) :=
      hN.mono fun z hz => (c.left_inv hz).symm
    have hOn : ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, D) ∞ c.symm (c (r y)) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, D)) (n := ∞) (x := p) _ (c.map_source hrSrc)).contMDiffAt
        (c.open_target.mem_nhds (c.map_source hrSrc))
    exact (hOn.comp y hCoord.contMDiffAt).congr_of_eventuallyEq hEq
  let U := {y | ∃ V : Set E, IsOpen V ∧ y ∈ V ∧ ∀ z ∈ V, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ r z}
  refine ⟨U, ?_, ?_, fun y hy => ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨V, hV, hy, hs⟩
    exact mem_of_superset (hV.mem_nhds hy) (fun z hz => ⟨V, hV, hz, hs⟩)
  · rintro _ ⟨p, rfl⟩
    exact hAround p
  · obtain ⟨V, _, hy', hs⟩ := hy
    exact (hs y hy').contMDiffWithinAt

end

end Uniruledness.AbelianCover
