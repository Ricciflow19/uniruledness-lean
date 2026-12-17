import Uniruledness.AbelianCover.CompactManifoldSmoothMapApprox
import Uniruledness.AbelianCover.DenseAffineImmersedEmbeddings

/-! A continuous map from a compact smooth manifold to a compact smooth
manifold of more than twice its dimension is homotopic to an immersed
closed embedding. The homotopy is induced by a small affine perturbation
in Euclidean space and a smooth neighborhood retraction. -/

namespace Uniruledness.AbelianCover

open ContinuousLinearMap Filter Function Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D F X M : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ, D) ∞ X]
  [CompactSpace X] [SecondCountableTopology X] [T2Space X]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]

section Submersion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

set_option maxHeartbeats 5800000 in
/-- A smooth map with a Euclidean lift through a smooth submersion is
homotopic to an immersed closed embedding in the general-position range.
Only the source and the image of the lift need to be compact. -/
theorem compactSource_smooth_exists_immersed_embedding_homotopic_of_submersion
    (f : C(X, M)) (h : C(X, E)) (hh : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ h)
    {U : Set E} (hU : IsOpen U) (hImage : range h ⊆ U) (r : E → M)
    (hr : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ r U)
    (hSub : ∀ y ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) r y))
    (hLift : ∀ x, r (h x) = f x) (hDim : 2 * finrank ℝ D < finrank ℝ F) :
    ∃ g : C(X, M), ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ g ∧ IsClosedEmbedding g ∧
      (∀ x, Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) g x)) ∧ f.Homotopic g := by
  obtain ⟨k, s, hs, hsEmb, hsImm⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, D)) (M := X)
  let V := EuclideanSpace ℝ (Fin k)
  let P := (V × ℝ) →L[ℝ] E
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let B : P := (snd ℝ V ℝ).smulRight u
  have hB : B ≠ 0 := by
    intro h0
    have hp := DFunLike.congr_fun h0 (0, 1)
    change (1 : ℝ) • u = 0 at hp
    exact hu (by simpa only [one_smul] using hp)
  have : Nontrivial P := ⟨⟨B, 0, hB⟩⟩
  obtain ⟨G, hDense, hGood⟩ := exists_dense_affine_immersed_embedding_parameters
    hU hh hs hsEmb.injective hsImm hr hSub hDim (Module.finrank_pos (R := ℝ) (M := P))
  obtain ⟨ε, hε, hNear⟩ := (isCompact_range h.continuous).exists_thickening_subset_open hU hImage
  have hBounded := (isCompact_range (hs.continuous.prodMk (continuous_const : Continuous (fun _ : X => (1 : ℝ))))).isBounded
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hBounded
  let K := max C 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  have hBall : (ball (0 : P) (ε / K)).Nonempty := ⟨0, mem_ball_self (div_pos hε hK)⟩
  obtain ⟨A, hAG, hABall⟩ := hDense.exists_mem_open isOpen_ball hBall
  have hSmall : ‖A‖ < ε / K := mem_ball_zero_iff.mp hABall
  have hDelta (x : X) : ‖A (s x, 1)‖ < ε := by
    calc
      ‖A (s x, 1)‖ ≤ ‖A‖ * ‖(s x, (1 : ℝ))‖ := A.le_opNorm _
      _ ≤ ‖A‖ * K := mul_le_mul_of_nonneg_left ((hC _ (mem_range_self x)).trans (le_max_left _ _)) (norm_nonneg _)
      _ < ε := (lt_div_iff₀ hK).mp hSmall
  let L (z : Set.Icc (0 : ℝ) 1 × X) := h z.2 + z.1.val • A (s z.2, 1)
  have hL : Continuous L := (hh.continuous.comp continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).smul
      (A.continuous.comp ((hs.continuous.comp continuous_snd).prodMk continuous_const)))
  have hLU (z : Set.Icc (0 : ℝ) 1 × X) : L z ∈ U := by
    apply hNear
    refine mem_thickening_iff.mpr ⟨h z.2, mem_range_self z.2, ?_⟩
    change dist (h z.2 + z.1.val • A (s z.2, 1)) (h z.2) < ε
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg z.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) z.1.property.2).trans_lt (hDelta z.2)
  have hL1 (x : X) : L (1, x) = affinePerturbedValue h s A x := by
    change h x + (1 : ℝ) • A (s x, 1) = h x + A (s x, 1)
    rw [one_smul]
  obtain ⟨hsmooth, hEmb', hImm'⟩ := hGood A hAG (fun x => hL1 x ▸ hLU (1, x))
  let g : C(X, M) := ⟨r ∘ affinePerturbedValue h s A, hsmooth.continuous⟩
  refine ⟨g, hsmooth, hEmb', hImm', ⟨{
    toFun := r ∘ L
    continuous_toFun := hr.continuousOn.comp_continuous hL hLU
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_ }⟩⟩
  · change r (h x + (0 : ℝ) • A (s x, 1)) = f x
    rw [zero_smul, add_zero]
    exact hLift x
  · change r (L (1, x)) = r (affinePerturbedValue h s A x)
    rw [hL1]

/-- A continuous map with a continuous Euclidean lift through a smooth
submersion has an embedded immersed representative in the
general-position dimension range. -/
theorem compactSource_exists_immersed_embedding_homotopic_of_submersion
    (f : C(X, M)) (h : C(X, E)) {U : Set E} (hU : IsOpen U) (hImage : range h ⊆ U) (r : E → M)
    (hr : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ r U)
    (hSub : ∀ y ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) r y))
    (hLift : ∀ x, r (h x) = f x) (hDim : 2 * finrank ℝ D < finrank ℝ F) :
    ∃ g : C(X, M), ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ g ∧ IsClosedEmbedding g ∧
      (∀ x, Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) g x)) ∧ f.Homotopic g := by
  obtain ⟨g, w, _, hw, hwImage, hwLift, H⟩ :=
    compactSource_exists_smoothLift_homotopicRel (D := F) (J := 𝓘(ℝ, D))
      f h hU hImage r hr hLift (S := ∅) (U := ∅) isClosed_empty mem_nhdsSet_empty contMDiffOn_empty
  obtain ⟨k, hk, hEmb, hImm, hHom⟩ := compactSource_smooth_exists_immersed_embedding_homotopic_of_submersion
    g w hw hU hwImage r hr hSub hwLift hDim
  exact ⟨k, hk, hEmb, hImm, H.homotopic.trans hHom⟩

end Submersion

variable [CompactSpace M] [Nonempty M]

set_option maxHeartbeats 3900000 in
/-- A smooth map into a compact smooth manifold of dimension greater
than twice that of the source is homotopic to an immersed closed embedding. -/
theorem compactManifold_smooth_exists_immersed_embedding_homotopic
    (f : C(X, M)) (hf : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ f)
    (hDim : 2 * finrank ℝ D < finrank ℝ F) :
    ∃ g : C(X, M), ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ g ∧ IsClosedEmbedding g ∧
      (∀ x, Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) g x)) ∧ f.Homotopic g := by
  obtain ⟨l, e, he, hEmb, hImm⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, F)) (M := M)
  let E := EuclideanSpace ℝ (Fin l)
  let e' : C(M, E) := ⟨e, he.continuous⟩
  let h := e'.comp f
  let r := compactNearestPoint e'
  obtain ⟨U, hU, hImage, hr, hSub⟩ :=
    compact_immersion_nearestPoint_smooth_submersion_on_neighborhood e' he hEmb.injective hImm
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (Nat.zero_le _ |>.trans_lt hDim)
  let m := Classical.choice (inferInstance : Nonempty M)
  have : Nontrivial (TangentSpace 𝓘(ℝ, F) m) := ‹Nontrivial F›
  have : Nontrivial E := (hImm m).nontrivial
  exact compactSource_smooth_exists_immersed_embedding_homotopic_of_submersion (F := F)
    f h (he.comp hf) hU (fun _ ⟨x, hx⟩ => hx ▸ hImage (mem_range_self (f x))) r hr hSub
    (fun x => compactNearestPoint_leftInverse e' hEmb.injective (f x)) hDim

/-- Every continuous map into a compact smooth manifold of dimension
greater than twice the source dimension has a smooth embedded,
immersed representative in its homotopy class. -/
theorem compactManifold_exists_immersed_embedding_homotopic
    (f : C(X, M)) (hDim : 2 * finrank ℝ D < finrank ℝ F) :
    ∃ g : C(X, M), ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ g ∧ IsClosedEmbedding g ∧
      (∀ x, Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) g x)) ∧ f.Homotopic g := by
  obtain ⟨g, hg, hHom⟩ := compactManifold_exists_smooth_homotopicRel (D := F) (J := 𝓘(ℝ, D)) f
    (S := ∅) (U := ∅) isClosed_empty mem_nhdsSet_empty contMDiffOn_empty
  obtain ⟨k, hk, hEmb, hImm, hHom'⟩ := compactManifold_smooth_exists_immersed_embedding_homotopic g hg hDim
  exact ⟨k, hk, hEmb, hImm, hHom.homotopic.trans hHom'⟩

end

end Uniruledness.AbelianCover
