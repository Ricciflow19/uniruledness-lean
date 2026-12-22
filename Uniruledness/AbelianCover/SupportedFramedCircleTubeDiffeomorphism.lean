import Uniruledness.AbelianCover.SurgeryRadialDiffeomorph
import Uniruledness.AbelianCover.DisjointFramedCircleTubes

/-! Extend relative coordinate changes of a framed circle tube to
the ambient manifold by the identity. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (d : ℕ) := 𝓘(ℝ, Euc d)

variable {M : Type} [TopologicalSpace M] [T2Space M]
  {n d : ℕ} [ChartedSpace (Euc n) M]

set_option maxHeartbeats 7200000 in
/-- A disk diffeomorphism supported away from the edge of a framed
tube extends to the ambient manifold and is the identity outside
that tube's smaller closed disk. -/
theorem exists_supported_framedCircleTube_diffeomorph
    (T : FramedInteriorCircleTube (J n) M d)
    (F : Euc d ≃ₘ^∞⟮J d, J d⟯ Euc d)
    (hImage : F '' ball 0 T.radius = ball 0 T.radius)
    {R : ℝ} (hR : R < T.radius) (hFix : ∀ v : Euc d, R ≤ ‖v‖ → F v = v) :
    ∃ D : M ≃ₘ^∞⟮J n, J n⟯ M,
      (∀ p v, ‖v‖ < T.radius → D (T.tube (p, v)) = T.tube (p, F v)) ∧
      EqOn D id (T.tube '' (univ ×ˢ closedBall (0 : Euc d) R))ᶜ := by
  classical
  let C := (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr F
  let K := T.tube '' (univ ×ˢ closedBall (0 : Euc d) R)
  have hKsrc : univ ×ˢ closedBall (0 : Euc d) R ⊆ T.tube.source := by
    rw [T.tube_source]
    exact prod_mono_right (closedBall_subset_ball hR)
  have hKclosed : IsClosed K :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image_of_continuousOn
      (T.tube.continuousOn_toFun.mono hKsrc)).isClosed
  have hKT : K ⊆ T.tube.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact T.tube.map_source (hKsrc hz)
  have hFs (z : Circle × Euc d) (hz : z ∈ T.tube.source) : C z ∈ T.tube.source := by
    rw [T.tube_source] at hz ⊢
    exact ⟨mem_univ _, hImage ▸ mem_image_of_mem F hz.2⟩
  have hFi (z : Circle × Euc d) (hz : z ∈ T.tube.source) : C.symm z ∈ T.tube.source := by
    rw [T.tube_source] at hz ⊢
    refine ⟨mem_univ _, ?_⟩
    obtain ⟨v, hv, he⟩ := hImage.symm ▸ hz.2
    change F.symm z.2 ∈ ball 0 T.radius
    rw [← he, F.symm_apply_apply]
    exact hv
  let f (x : M) := if x ∈ T.tube.target then T.tube (C (T.tube.symm x)) else x
  let g (x : M) := if x ∈ T.tube.target then T.tube (C.symm (T.tube.symm x)) else x
  have hForward (x : M) (hx : x ∈ T.tube.target) : f x ∈ T.tube.target := by
    rw [show f x = _ from ite_eq_left hx]
    exact T.tube.map_source (hFs _ (T.tube.map_target hx))
  have hBackward (x : M) (hx : x ∈ T.tube.target) : g x ∈ T.tube.target := by
    rw [show g x = _ from ite_eq_left hx]
    exact T.tube.map_source (hFi _ (T.tube.map_target hx))
  have hLeft (x : M) : g (f x) = x := by
    by_cases h : x ∈ T.tube.target
    · rw [show g (f x) = _ from ite_eq_left (hForward x h), show f x = _ from ite_eq_left h,
        T.tube.left_inv (hFs _ (T.tube.map_target h)), C.symm_apply_apply, T.tube.right_inv h]
    · rw [show f x = x from ite_eq_right h, show g x = x from ite_eq_right h]
  have hRight (x : M) : f (g x) = x := by
    by_cases h : x ∈ T.tube.target
    · rw [show f (g x) = _ from ite_eq_left (hBackward x h), show g x = _ from ite_eq_left h,
        T.tube.left_inv (hFi _ (T.tube.map_target h)), C.apply_symm_apply, T.tube.right_inv h]
    · rw [show g x = x from ite_eq_right h, show f x = x from ite_eq_right h]
  have hNorm (x : M) (hx : x ∈ T.tube.target) (hk : x ∉ K) : R ≤ ‖(T.tube.symm x).2‖ := by
    by_contra! h
    exact hk ⟨T.tube.symm x, ⟨mem_univ _, mem_closedBall_zero_iff.mpr h.le⟩, T.tube.right_inv hx⟩
  have hFout (x : M) (hx : x ∉ K) : f x = x := by
    by_cases h : x ∈ T.tube.target
    · rw [show f x = _ from ite_eq_left h]
      change T.tube ((T.tube.symm x).1, F (T.tube.symm x).2) = x
      rw [hFix _ (hNorm x h hx)]
      exact T.tube.right_inv h
    · exact ite_eq_right h
  have hGout (x : M) (hx : x ∉ K) : g x = x := by
    exact (congrArg g (hFout x hx).symm).trans (hLeft x)
  have hSmoothF : ContMDiffOn (J n) (J n) ∞ (fun x => T.tube (C (T.tube.symm x))) T.tube.target :=
    T.smooth.comp (C.contMDiff.comp_contMDiffOn T.inv_smooth)
      (fun x hx => hFs _ (T.tube.map_target hx))
  have hSmoothG : ContMDiffOn (J n) (J n) ∞ (fun x => T.tube (C.symm (T.tube.symm x))) T.tube.target :=
    T.smooth.comp (C.symm.contMDiff.comp_contMDiffOn T.inv_smooth)
      (fun x hx => hFi _ (T.tube.map_target hx))
  let D : M ≃ₘ^∞⟮J n, J n⟯ M :=
    { toFun := f
      invFun := g
      left_inv := hLeft
      right_inv := hRight
      contMDiff_toFun := by
        intro x
        by_cases hx : x ∈ T.tube.target
        · apply (hSmoothF.contMDiffAt (T.tube.open_target.mem_nhds hx)).congr_of_eventuallyEq
          exact (T.tube.open_target.eventually_mem hx).mono fun _ hy => ite_eq_left hy
        · have hK : x ∈ Kᶜ := fun hk => hx (hKT hk)
          apply (contMDiff_id x).congr_of_eventuallyEq
          exact (hKclosed.isOpen_compl.eventually_mem hK).mono hFout
      contMDiff_invFun := by
        intro x
        by_cases hx : x ∈ T.tube.target
        · apply (hSmoothG.contMDiffAt (T.tube.open_target.mem_nhds hx)).congr_of_eventuallyEq
          exact (T.tube.open_target.eventually_mem hx).mono fun _ hy => ite_eq_left hy
        · have hK : x ∈ Kᶜ := fun hk => hx (hKT hk)
          apply (contMDiff_id x).congr_of_eventuallyEq
          exact (hKclosed.isOpen_compl.eventually_mem hK).mono hGout }
  refine ⟨D, ?_, hFout⟩
  intro p v hv
  have hs : (p, v) ∈ T.tube.source := T.tube_source.symm ▸ ⟨mem_univ _, mem_ball_zero_iff.mpr hv⟩
  change f (T.tube (p, v)) = _
  rw [show f (T.tube (p, v)) = _ from ite_eq_left (T.tube.map_source hs), T.tube.left_inv hs]
  rfl

end

end Uniruledness.AbelianCover
