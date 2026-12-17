import Uniruledness.AbelianCover.CompactImmersionSmoothRetraction
import Uniruledness.AbelianCover.ProjectionHomotopyFrameTransfer
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Homotopy.Basic

/-! Continuous maps into compact native smooth manifolds can be
smoothed up to homotopy using a Euclidean embedding and its smooth
nearby retraction. A continuous projected frame transports along the
homotopy. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Submodule Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D M : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X] {J : ModelWithCorners ℝ E H}
  [IsManifold J ∞ X] [CompactSpace X] [T2Space X]

section Lift

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 3600000 in
/-- A continuous Euclidean lift can be smoothed while its image stays
in the open set where the target retraction is smooth. -/
theorem compactSource_exists_smoothLift_homotopicRel
    (f : C(X, M)) (v : C(X, F)) {V : Set F} (hV : IsOpen V) (hImage : range v ⊆ V)
    (r : F → M) (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, D) ∞ r V)
    (hLift : ∀ x, r (v x) = f x) {S U : Set X} (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S)
    (hv : ContMDiffOn J 𝓘(ℝ, F) ∞ v U) :
    ∃ (g : C(X, M)) (w : C(X, F)), ContMDiff J 𝓘(ℝ, D) ∞ g ∧ ContMDiff J 𝓘(ℝ, F) ∞ w ∧
      range w ⊆ V ∧ (∀ x, r (w x) = g x) ∧ f.HomotopicRel g S := by
  obtain ⟨ε, hε, hNear⟩ := (isCompact_range v.continuous).exists_thickening_subset_open hV hImage
  obtain ⟨w, hw, hW, _⟩ :=
    v.continuous.exists_contMDiff_approx_and_eqOn J (⊤ : ℕ∞) (ε := fun _ => ε) continuous_const
      (fun _ => hε) hS hU hv
  let K (z : Set.Icc (0 : ℝ) 1 × X) : F := v z.2 + z.1.val • (w z.2 - v z.2)
  have hK : Continuous K := (v.continuous.comp continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).smul ((w.property.continuous.sub v.continuous).comp continuous_snd))
  have hKV (z : Set.Icc (0 : ℝ) 1 × X) : K z ∈ V := by
    apply hNear
    refine mem_thickening_iff.mpr ⟨v z.2, mem_range_self z.2, ?_⟩
    have hD : ‖w z.2 - v z.2‖ < ε := by simpa only [dist_eq_norm] using hw z.2
    change dist (v z.2 + z.1.val • (w z.2 - v z.2)) (v z.2) < ε
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg z.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) z.1.property.2).trans_lt hD
  have hK0 (x : X) : K (0, x) = v x := by
    change v x + (0 : ℝ) • (w x - v x) = v x
    rw [zero_smul, add_zero]
  have hK1 (x : X) : K (1, x) = w x := by
    change v x + (1 : ℝ) • (w x - v x) = w x
    rw [one_smul, add_sub_cancel]
  have hwV (x : X) : w x ∈ V := hK1 x ▸ hKV (1, x)
  let w' : C(X, F) := ⟨w, w.property.continuous⟩
  let g : C(X, M) := ⟨fun x => r (w x), hr.continuousOn.comp_continuous w.property.continuous hwV⟩
  have hg : ContMDiff J 𝓘(ℝ, D) ∞ g := by
    intro x
    exact ((hr (w x) (hwV x)).contMDiffAt (hV.mem_nhds (hwV x))).comp x (w.property x)
  refine ⟨g, w', hg, w.property, range_subset_iff.mpr hwV, fun _ => rfl, ⟨{
    toFun := r ∘ K
    continuous_toFun := hr.continuousOn.comp_continuous hK hKV
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_
    prop' := fun t x hx => ?_ }⟩⟩
  · change r (K (0, x)) = f x
    rw [hK0]
    exact hLift x
  · change r (K (1, x)) = r (w x)
    rw [hK1]
  · have hEq : K (t, x) = v x := by
      change v x + t.val • (w x - v x) = v x
      rw [hW hx, sub_self, smul_zero, add_zero]
    change r (K (t, x)) = f x
    rw [hEq]
    exact hLift x

end Lift

variable [CompactSpace M] [Nonempty M]

/-- A continuous map into a compact smooth manifold is homotopic
to a smooth map relative to a closed set where it is already smooth
on a neighborhood. -/
theorem compactManifold_exists_smooth_homotopicRel
    (f : C(X, M)) {S U : Set X} (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S)
    (hf : ContMDiffOn J 𝓘(ℝ, D) ∞ f U) :
    ∃ g : C(X, M), ContMDiff J 𝓘(ℝ, D) ∞ g ∧ f.HomotopicRel g S := by
  obtain ⟨k, e, he, hEmb, hImm⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, D)) (M := M)
  let F := EuclideanSpace ℝ (Fin k)
  let e' : C(M, F) := ⟨e, he.continuous⟩
  obtain ⟨V, hV, hImage, hr⟩ :=
    compact_immersion_nearestPoint_smooth_on_neighborhood e' he hEmb.injective hImm
  let r := compactNearestPoint e'
  let v := e'.comp f
  have hv : ContMDiffOn J 𝓘(ℝ, F) ∞ v U := he.comp_contMDiffOn hf
  obtain ⟨g, _, hg, _, _, _, H⟩ := compactSource_exists_smoothLift_homotopicRel f v hV
    (fun _ ⟨x, hx⟩ => hx ▸ hImage (mem_range_self (f x))) r hr
    (fun x => compactNearestPoint_leftInverse e' hEmb.injective (f x)) hS hU hv
  exact ⟨g, hg, H⟩

section ProjectionFrame

variable {Y : Type*} [MetricSpace Y] [ChartedSpace H Y] [IsManifold J ∞ Y]
  [CompactSpace Y]
variable {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [Fintype ι]

/-- Smooth approximation through a relative homotopy retains a continuous
orthonormal frame of a fixed-rank pulled-back projection model. -/
theorem compactManifold_exists_smooth_framed_homotopicRel
    (f : C(Y, M)) {S U : Set Y} (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S)
    (hf : ContMDiffOn J 𝓘(ℝ, D) ∞ f U)
    (P : C(M, F →L[ℝ] F)) (hP : ∀ y v, P y (P y v) = P y v)
    (hRank : ∀ y, finrank ℝ (P y).range = Fintype.card ι)
    (b : C(Y, ι → F)) (hB : ∀ y, Orthonormal ℝ (b y))
    (hFix : ∀ y i, P (f y) (b y i) = b y i) :
    ∃ (g : C(Y, M)) (c : C(Y, ι → F)), ContMDiff J 𝓘(ℝ, D) ∞ g ∧
      f.HomotopicRel g S ∧ EqOn c b S ∧ (∀ y, Orthonormal ℝ (c y)) ∧
      ∀ y, Submodule.span ℝ (range (c y)) = (P (g y)).range := by
  obtain ⟨g, hg, ⟨H⟩⟩ := compactManifold_exists_smooth_homotopicRel f hS hU hf
  obtain ⟨c, hc, hOrtho, hSpan⟩ := continuous_projectionFrame_transport_of_homotopyRel H P hP hRank b hB hFix
  exact ⟨g, c, hg, ⟨H⟩, hc, hOrtho, hSpan⟩

end ProjectionFrame

end

end Uniruledness.AbelianCover
