import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Continuous frames of smooth orthogonal projection ranges on compact
manifolds can be smoothed while keeping any prescribed smooth portion. -/

namespace Uniruledness.AbelianCover

open Function Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E H M F J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Fintype J]

/-- A continuous independent frame fixed by a smooth contraction can
be smoothed inside its image, relative to a closed set where the initial
frame is already smooth. -/
theorem exists_smooth_projection_frame_eqOn {P : M → F →L[ℝ] F} (hP : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ P)
    (hContraction : ∀ x v, ‖P x v‖ ≤ ‖v‖)
    {f : M → J → F} (hf : Continuous f) (hLI : ∀ x, LinearIndependent ℝ (f x))
    (hFix : ∀ x j, P x (f x j) = f x j)
    {S U : Set M} (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S) (hSmooth : ContMDiffOn I 𝓘(ℝ, J → F) ∞ f U) :
    ∃ g : M → J → F,
      (∀ j, ContMDiff I 𝓘(ℝ, F) ∞ (fun x => g x j)) ∧
      (∀ x, LinearIndependent ℝ (g x)) ∧
      (∀ x j, g x j ∈ (P x).toLinearMap.range) ∧ EqOn g f S := by
  let independent : Set (J → F) := {v | LinearIndependent ℝ v}
  have hCompact : IsCompact (range f) := isCompact_range hf
  obtain ⟨ε, hε, hNear⟩ :=
    hCompact.exists_thickening_subset_open (t := independent) isOpen_setOfPred_linearIndependent
      (range_subset_iff.mpr hLI)
  obtain ⟨v, hDist, hEq, _⟩ :=
    hf.exists_contMDiff_approx_and_eqOn I (⊤ : ℕ∞) continuous_const (fun _ => hε) hS hU hSmooth
  let g (x : M) (j : J) := P x (v x j)
  have hClose (x : M) : dist (g x) (f x) < ε := by
    rw [dist_pi_lt_iff hε]
    intro j
    have hj := (dist_pi_lt_iff hε).mp (hDist x) j
    apply lt_of_le_of_lt _ hj
    rw [dist_eq_norm, dist_eq_norm]
    simpa only [g, map_sub, hFix x j] using hContraction x (v x j - f x j)
  refine ⟨g, ?_, fun x => hNear ?_, fun x j => ⟨v x j, rfl⟩, ?_⟩
  · intro j
    have hEval : ContMDiff 𝓘(ℝ, J → F) 𝓘(ℝ, F) ∞ (fun a : J → F => a j) :=
      (contDiff_apply ℝ (fun _ : J => F) j).contMDiff
    exact hP.clm_apply (hEval.comp v.contMDiff)
  · exact mem_thickening_iff.mpr ⟨f x, mem_range_self x, (hClose x)⟩
  · intro x hx
    funext j
    exact (congrArg (fun a : J → F => P x (a j)) (hEq hx)).trans (hFix x j)

/-- A continuous spanning frame of a smooth orthogonal projection
family of fixed rank can be replaced by a smooth spanning frame. -/
theorem exists_smooth_orthogonal_projection_frame_eqOn
    (V : M → Submodule ℝ F) (hP : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ (fun x => (V x).starProjection))
    (hRank : ∀ x, Module.finrank ℝ (V x) = Fintype.card J)
    {f : M → J → F} (hf : Continuous f) (hLI : ∀ x, LinearIndependent ℝ (f x))
    (hMem : ∀ x j, f x j ∈ V x)
    {S U : Set M} (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S) (hSmooth : ContMDiffOn I 𝓘(ℝ, J → F) ∞ f U) :
    ∃ g : M → J → F,
      (∀ j, ContMDiff I 𝓘(ℝ, F) ∞ (fun x => g x j)) ∧
      (∀ x, LinearIndependent ℝ (g x)) ∧
      (∀ x, Submodule.span ℝ (range (g x)) = V x) ∧ EqOn g f S := by
  obtain ⟨g, hg, hGi, hMemG, hEq⟩ := exists_smooth_projection_frame_eqOn hP
    (fun x v => (V x).norm_starProjection_apply_le v) hf hLI
    (fun x j => (V x).starProjection_eq_self_iff.mpr (hMem x j)) hS hU hSmooth
  refine ⟨g, hg, hGi, fun x => ?_, hEq⟩
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have h := hMemG x j
    rwa [Submodule.range_starProjection] at h
  · rw [finrank_span_eq_card (hGi x), hRank]

end

end Uniruledness.AbelianCover
