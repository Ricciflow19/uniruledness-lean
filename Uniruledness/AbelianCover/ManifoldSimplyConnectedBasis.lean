import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! A real manifold with corners has a neighborhood basis of
contractible chart domains. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped Manifold

noncomputable section

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]

set_option maxHeartbeats 5300000 in
/-- A real model with corners has convex range, so one can use convex
chart neighborhoods at any point, including boundary points. -/
theorem exists_simplyConnected_open_chart_neighborhood
    (I : ModelWithCorners ℝ E H) (x : X) {O : Set X} (hO : IsOpen O) (hx : x ∈ O) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ IsSimplyConnected U := by
  let c := chartAt H x
  let q := I (c x)
  let S := c.target ∩ c.symm ⁻¹' O
  have hxC : x ∈ c.source := mem_chart_source H x
  have hS : IsOpen S := c.symm.isOpen_inter_preimage hO
  have hqS : q ∈ I.symm ⁻¹' S := by
    change I.symm (I (c x)) ∈ S
    rw [I.left_inv]
    refine ⟨c.map_source hxC, ?_⟩
    change c.symm (c x) ∈ O
    rwa [c.left_inv hxC]
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp (hS.preimage I.continuous_symm) q hqS
  let U := c.source ∩ (I ∘ c) ⁻¹' ball q r
  let V := ball q r ∩ range I
  have hU : IsOpen U := c.isOpen_inter_preimage ((isOpen_ball (x := q) (ε := r)).preimage I.continuous)
  have hxU : x ∈ U := ⟨hxC, mem_ball_self hr⟩
  have hV (z : V) : I.symm z.1 ∈ S := hBall z.2.1
  have hUO : U ⊆ O := by
    intro y hy
    have h := hBall hy.2
    change I.symm (I (c y)) ∈ S at h
    rw [I.left_inv] at h
    exact c.left_inv hy.1 ▸ h.2
  let f (y : U) : V := ⟨I (c y.1), y.2.2, mem_range_self _⟩
  let g (z : V) : U := by
    have hzT := (hV z).1
    refine ⟨c.symm (I.symm z.1), c.map_target hzT, ?_⟩
    change I (c (c.symm (I.symm z.1))) ∈ ball q r
    rw [c.right_inv hzT, I.right_inv z.2.2]
    exact z.2.1
  let D : U ≃ₜ V :=
    { toFun := f
      invFun := g
      left_inv := fun y => Subtype.ext ((congrArg c.symm (I.left_inv (c y.1))).trans (c.left_inv y.2.1))
      right_inv := fun z => Subtype.ext ((congrArg I (c.right_inv (hV z).1)).trans (I.right_inv z.2.2))
      continuous_toFun := (I.continuous.comp (c.continuousOn.comp_continuous continuous_subtype_val
        (fun y => y.2.1))).subtype_mk _
      continuous_invFun := (c.continuousOn_symm.comp_continuous
        (I.continuous_symm.comp continuous_subtype_val) (fun z => (hV z).1)).subtype_mk _ }
  have hConv : Convex ℝ V := (convex_ball q r).inter I.convex_range
  have hqV : q ∈ V := ⟨mem_ball_self hr, mem_range_self _⟩
  let : ContractibleSpace V := hConv.contractibleSpace ⟨q, hqV⟩
  exact ⟨U, hU, hxU, hUO, D.toHomotopyEquiv.simplyConnectedSpace⟩

end

end Uniruledness.AbelianCover
