import Uniruledness.AbelianCover.ImmersedTangentProjection
import Uniruledness.AbelianCover.SphereImmersionProjectedNormalFrame
import Uniruledness.AbelianCover.SmoothProjectionFrame
import Uniruledness.AbelianCover.SmoothGramSchmidtFrame

/-! Under a Euclidean immersion of the ambient manifold, the
projected normal bundle of an immersed two-sphere is the difference
of two smooth orthogonal projectors. Its continuous framing can
therefore be smoothed. -/

namespace Uniruledness.AbelianCover

open Bundle Function InnerProductSpace Metric Module Set Submodule Topology
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- For nested subspaces, the difference of their orthogonal
projections projects onto the complementary part of the larger one. -/
theorem starProjection_inf_orthogonal_eq_sub_of_le {A B : Submodule ℝ F} (h : A ≤ B) :
    (B ⊓ Aᗮ).starProjection = B.starProjection - A.starProjection := by
  ext x
  change (B ⊓ Aᗮ).starProjection x = B.starProjection x - A.starProjection x
  apply (B ⊓ Aᗮ).eq_starProjection_of_mem_orthogonal
  · refine ⟨B.sub_mem (B.orthogonalProjectionOnto x).property
      (h (A.orthogonalProjectionOnto x).property), ?_⟩
    apply (A.mem_orthogonal _).mpr
    intro v hv
    rw [inner_sub_right, ← B.inner_starProjection_left_eq_right, ← A.inner_starProjection_left_eq_right,
      B.starProjection_eq_self_iff.mpr (h hv), A.starProjection_eq_self_iff.mpr hv, sub_self]
  · apply ((B ⊓ Aᗮ).mem_orthogonal _).mpr
    intro v hv
    rw [show x - (B.starProjection x - A.starProjection x) =
        (x - B.starProjection x) + A.starProjection x by abel,
      inner_add_right, inner_right_of_mem_orthogonal hv.1 (B.sub_starProjection_mem_orthogonal x), zero_add]
    exact inner_left_of_mem_orthogonal (A.orthogonalProjectionOnto x).property hv.2

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace W] [ChartedSpace H W]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ W]

private abbrev D := EuclideanSpace ℝ (Fin 3)
private abbrev SphereTwo := sphere (0 : D) 1
local instance smoothProjectedNormalSphereFinrank : Fact (Module.finrank ℝ D = 2 + 1) := ⟨by simp [D]⟩

set_option maxHeartbeats 8000000 in
/-- A continuous orthonormal frame of the projected normal bundle
of a smooth immersed sphere can be made smooth. -/
theorem sphereImmersion_smooth_projected_normal_frame_of_continuous
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {m r : ℕ} [Fact (Module.finrank ℝ A = m + 1)]
    {f : sphere (0 : A) 1 → W} (hf : ContMDiff (𝓡 m) I ∞ f)
    (hfInj : ∀ z, Injective (mfderiv (𝓡 m) I f z))
    {e : W → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e) (heInj : ∀ w, Injective (mfderiv I 𝓘(ℝ, F) e w))
    (v : C(sphere (0 : A) 1, Fin r → F)) (hvO : ∀ z, Orthonormal ℝ (v z))
    (hvSpan : ∀ z, Submodule.span ℝ (range (v z)) =
      (mvfderiv I e (f z)).toLinearMap.range ⊓ (mvfderiv (𝓡 m) (e ∘ f) z).toLinearMap.rangeᗮ) :
    ∃ n : sphere (0 : A) 1 → Fin r → F,
      (∀ j, ContMDiff (𝓡 m) 𝓘(ℝ, F) ∞ (fun z => n z j)) ∧
      (∀ z, Orthonormal ℝ (n z)) ∧
      ∀ z, Submodule.span ℝ (range (n z)) =
        (mvfderiv I e (f z)).toLinearMap.range ⊓ (mvfderiv (𝓡 m) (e ∘ f) z).toLinearMap.rangeᗮ := by
  letI : CompactSpace (sphere (0 : A) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let B (z : sphere (0 : A) 1) := (mvfderiv I e (f z)).toLinearMap.range
  let T (z : sphere (0 : A) 1) := (mvfderiv (𝓡 m) (e ∘ f) z).toLinearMap.range
  let V (z : sphere (0 : A) 1) := B z ⊓ (T z)ᗮ
  have hDiff (z : sphere (0 : A) 1) : mvfderiv (𝓡 m) (e ∘ f) z =
      (mvfderiv I e (f z)).comp (mfderiv (𝓡 m) I f z) :=
    mvfderiv_comp z ((he (f z)).mdifferentiableAt (by simp)) ((hf z).mdifferentiableAt (by simp))
  have hAInj (z : sphere (0 : A) 1) : Injective (mfderiv (𝓡 m) 𝓘(ℝ, F) (e ∘ f) z) := by
    change Injective (mvfderiv (𝓡 m) (e ∘ f) z)
    rw [hDiff]
    exact (heInj (f z)).comp (hfInj z)
  have hAB (z : sphere (0 : A) 1) : T z ≤ B z := by
    unfold T B
    rw [hDiff, ContinuousLinearMap.toLinearMap_comp]
    exact LinearMap.range_comp_le_range _ _
  have hV : ContMDiff (𝓡 m) 𝓘(ℝ, F →L[ℝ] F) ∞ (fun z => (V z).starProjection) := by
    have hB := (contMDiff_starProjection_mfderiv_range_of_immersion he heInj).comp hf
    have hA := contMDiff_starProjection_mfderiv_range_of_immersion (he.comp hf) hAInj
    have h := hB.sub hA
    exact h.congr fun z => starProjection_inf_orthogonal_eq_sub_of_le (hAB z)
  have hSpan (z : sphere (0 : A) 1) : Submodule.span ℝ (range (v z)) = V z := hvSpan z
  have hRank (z : sphere (0 : A) 1) : finrank ℝ (V z) = Fintype.card (Fin r) := by
    rw [← hSpan z, finrank_span_eq_card (hvO z).linearIndependent]
  have hMem (z : sphere (0 : A) 1) (j : Fin r) : v z j ∈ V z :=
    hSpan z ▸ Submodule.subset_span (mem_range_self j)
  obtain ⟨n, hn, hLI, hN, _⟩ := exists_smooth_orthogonal_projection_frame_eqOn V hV hRank
    v.continuous (fun z => (hvO z).linearIndependent) hMem isClosed_empty mem_nhdsSet_empty contMDiffOn_empty
  exact ⟨fun z => gramSchmidtNormed ℝ (n z), contMDiff_gramSchmidtNormed_frame hn hLI,
    fun z => gramSchmidtNormed_orthonormal (hLI z), fun z =>
      (span_gramSchmidtNormed_range (𝕜 := ℝ) (n z)).trans ((span_gramSchmidt (𝕜 := ℝ) (n z)).trans (hN z))⟩

set_option maxHeartbeats 8000000 in
/-- A smooth immersed two-sphere with framed pulled-back ambient
tangent space has a smooth projected normal frame in any smooth
Euclidean immersion of the ambient manifold. -/
theorem sphereImmersion_has_smooth_projected_normal_frame
    {r : ℕ} (hr : 3 ≤ r) (p : SphereTwo)
    {f : SphereTwo → W} (hf : ContMDiff (𝓡 2) I ∞ f)
    (hfInj : ∀ z, Injective (mfderiv (𝓡 2) I f z))
    {e : W → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e) (heInj : ∀ w, Injective (mfderiv I 𝓘(ℝ, F) e w))
    (frame : C(SphereTwo, Fin (r + 2) → F)) (hFrame : ∀ z, Orthonormal ℝ (frame z))
    (hSpan : ∀ z, Submodule.span ℝ (range (frame z)) = (mvfderiv I e (f z)).toLinearMap.range) :
    ∃ n : SphereTwo → Fin r → F, (∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, F) ∞ (fun z => n z j)) ∧
      (∀ z, Orthonormal ℝ (n z)) ∧
      ∀ z, Submodule.span ℝ (range (n z)) =
        (mvfderiv I e (f z)).toLinearMap.range ⊓ (mvfderiv (𝓡 2) (e ∘ f) z).toLinearMap.rangeᗮ := by
  let G (w : W) := (mvfderiv I e w).toLinearMap
  have hG : Continuous (fun v : TangentBundle I W => G v.proj v.2) := by
    have h := continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.comp
      (he.continuous_tangentMap (by simp : (1 : ℕ∞ω) ≤ ∞)))
    exact h
  let Q : OnePoint ℂ ≃ₜ SphereTwo :=
    onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp [Complex.finrank_real_complex])
  let U := (Q : C(OnePoint ℂ, SphereTwo))
  obtain ⟨v, vo, vs⟩ := sphereImmersion_has_projected_normal_frame hr p hf hfInj G hG heInj U
    (frame.comp U) (fun x => hFrame (Q x)) (fun x => hSpan (Q x))
  let v' := v.comp (Q.symm : C(SphereTwo, OnePoint ℂ))
  have hvO (z : SphereTwo) : Orthonormal ℝ (v' z) := vo (Q.symm z)
  have hvSpan (z : SphereTwo) : Submodule.span ℝ (range (v' z)) =
      (mvfderiv I e (f z)).toLinearMap.range ⊓ (mvfderiv (𝓡 2) (e ∘ f) z).toLinearMap.rangeᗮ := by
    have h := vs (Q.symm z)
    change Submodule.span ℝ (range (v' z)) =
      (mvfderiv I e (f (Q (Q.symm z)))).toLinearMap.range ⊓ (((mfderiv (𝓡 2) I f (Q (Q.symm z))).toLinearMap.range).map
        (G (f (Q (Q.symm z)))))ᗮ at h
    rw [Q.apply_symm_apply] at h
    have hAeq : (mvfderiv (𝓡 2) (e ∘ f) z).toLinearMap.range = ((mfderiv (𝓡 2) I f z).toLinearMap.range).map (G (f z)) := by
      have hDiff := mvfderiv_comp z ((he (f z)).mdifferentiableAt (by simp)) ((hf z).mdifferentiableAt (by simp))
      rw [hDiff, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
    rw [h]
    rw [hAeq]
  exact sphereImmersion_smooth_projected_normal_frame_of_continuous hf hfInj he heInj v' hvO hvSpan

end

end Uniruledness.AbelianCover
