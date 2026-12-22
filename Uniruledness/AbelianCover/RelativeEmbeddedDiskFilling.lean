import Uniruledness.AbelianCover.DiskCylinderBoundaryRetraction
import Uniruledness.AbelianCover.RelativeEmbeddingIntoCompactManifold

/-! A nullhomotopy supplies a continuous disk filling. The
relative general-position approximation smooths and embeds it
while preserving an outer collar and avoiding a smooth obstacle
away from the preserved collar. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {D M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace M]

/-- Extend a continuous map on the closed exterior of the unit
ball when its restriction to the unit sphere is nullhomotopic. -/
theorem exists_continuous_fill_unitSphere_exterior
    {a : D → M} (ha : ContinuousOn a (ball (0 : D) 1)ᶜ)
    (m : M) (H : C(I × sphere (0 : D) 1, M))
    (h₀ : ∀ z, H (0, z) = m) (h₁ : ∀ z, H (1, z) = a z.val) :
    ∃ f : C(D, M), EqOn f a (ball (0 : D) 1)ᶜ := by
  classical
  let K := closedBall (0 : D) 1
  let L := (ball (0 : D) 1)ᶜ
  obtain ⟨F, _, hF⟩ := exists_disk_homotopy_extension D
    (ContinuousMap.const K m) H h₀
  let inner : C(K, M) :=
    ⟨fun x => F (1, x), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let f (x : D) := if hx : x ∈ K then inner ⟨x, hx⟩ else a x
  have hInner (x : K) : f x.val = inner x := dite_eq_left x.property
  have hOuter : EqOn f a L := by
    intro x hx
    by_cases hy : x ∈ K
    · rw [show f x = inner ⟨x, hy⟩ from dite_eq_left hy]
      have hX : ‖x‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hy)
        (le_of_not_gt (fun hl => hx (mem_ball_zero_iff.mpr hl)))
      let z : sphere (0 : D) 1 := ⟨x, mem_sphere_zero_iff_norm.mpr hX⟩
      exact (hF 1 z).trans (h₁ z)
    · exact dite_eq_right hy
  have hfK : ContinuousOn f K := continuousOn_iff_continuous_domRestrict.mpr
    (inner.continuous.congr (fun x => (hInner x).symm))
  have hfL : ContinuousOn f L := ha.congr hOuter
  have hCover : K ∪ L = univ := eq_univ_of_forall fun x =>
    if hx : x ∈ ball (0 : D) 1 then Or.inl (ball_subset_closedBall hx) else Or.inr hx
  have hf := hfK.union_of_isClosed hfL isClosed_closedBall isOpen_ball.isClosed_compl
  exact ⟨⟨f, continuousOn_univ.mp (hCover ▸ hf)⟩, hOuter⟩

end

section Embedded

variable {D D' F Y M : Type}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Y] [ChartedSpace D' Y] [IsManifold 𝓘(ℝ, D') ∞ Y] [SecondCountableTopology Y]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]

/-- A smooth immersed exterior collar, with nullhomotopic
inner sphere, bounds a smooth embedded disk in the stated
dimension range. Its interior off the fixed collar avoids the
given obstacle. The disk has outer radius `R`, and the collar
is held fixed from radius `ρ` to `R`. -/
theorem exists_relative_embedded_disk_filling
    {a : D → M} (ha : ContinuousOn a (ball (0 : D) 1)ᶜ)
    (hSmooth : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ a (closedBall (0 : D) 1)ᶜ)
    (m : M) (H : C(I × sphere (0 : D) 1, M))
    (h₀ : ∀ z, H (0, z) = m) (h₁ : ∀ z, H (1, z) = a z.val)
    {ρ R : ℝ} (hρ : 1 < ρ) (hρR : ρ < R)
    {k : Y → M} (hk : ContMDiff 𝓘(ℝ, D') 𝓘(ℝ, F) ∞ k)
    (hSelfDim : 2 * finrank ℝ D < finrank ℝ F)
    (hObstacleDim : finrank ℝ D + finrank ℝ D' < finrank ℝ F)
    (hBaseInj : InjOn a (closedBall (0 : D) R \ ball 0 ρ))
    (hBaseImm : ∀ x ∈ closedBall (0 : D) R \ ball 0 ρ,
      Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) a x)) :
    ∃ g : D → M, ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ g (closedBall (0 : D) R) ∧
      IsClosedEmbedding (fun x : closedBall (0 : D) R => g x.val) ∧
      (∀ x ∈ closedBall (0 : D) R, Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) g x)) ∧
      EqOn g a (closedBall (0 : D) R \ ball 0 ρ) ∧
      Disjoint (g '' ball (0 : D) ρ) (range k) := by
  let K := closedBall (0 : D) R
  let L := K \ ball 0 ρ
  let O := (closedBall (0 : D) 1)ᶜ
  have hO : IsOpen O := isClosed_closedBall.isOpen_compl
  have hLO : L ⊆ O := by
    intro x hx hx'
    exact hx.2 (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx').trans_lt hρ))
  have hOutside : O ⊆ (ball (0 : D) 1)ᶜ :=
    compl_subset_compl.mpr ball_subset_closedBall
  obtain ⟨f, hF⟩ := exists_continuous_fill_unitSphere_exterior ha m H h₀ h₁
  have hEq : EqOn f a O := hF.mono hOutside
  have hFImm (x : D) (hx : x ∈ L) : Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) f x) := by
    have he : (f : D → M) =ᶠ[𝓝 x] a :=
      (hO.eventually_mem (hLO hx)).mono (fun _ hy => hEq hy)
    have hd : mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) f x = mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) a x :=
      he.mfderiv_eq
    exact hd.symm ▸ hBaseImm x hx
  obtain ⟨g, hg, hEmbed, hImm, hDisj, hHom⟩ :=
    exists_relative_immersed_embedding_into_compact_manifold f (isCompact_closedBall _ _)
      (isClosed_closedBall.inter isOpen_ball.isClosed_compl) (show L ⊆ K from sdiff_subset)
      hO hLO (hSmooth.congr hEq) hk hSelfDim hObstacleDim
      (hBaseInj.congr (hEq.symm.mono hLO)) hFImm
  refine ⟨g, hg, hEmbed, hImm, ?_, hDisj.mono_left (image_mono ?_)⟩
  · intro x hx
    have he := hHom.fst_eq_snd (x := (⟨x, hx.1⟩ : K)) hx
    exact he.symm.trans (hEq (hLO hx))
  · intro x hx
    have hK : x ∈ K := mem_closedBall_zero_iff.mpr
      ((mem_ball_zero_iff.mp hx).le.trans hρR.le)
    exact ⟨hK, fun hx' => hx'.2 hx⟩

end Embedded

end Uniruledness.AbelianCover
