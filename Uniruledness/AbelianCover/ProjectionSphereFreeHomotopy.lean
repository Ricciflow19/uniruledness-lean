import Uniruledness.AbelianCover.ProjectionSphereFrameTransfer
import Uniruledness.AbelianCover.ComplexRoundSphereCharts

/-! The existence of an unbased frame of a sphere's pulled-back
projection ranges is invariant under a free homotopy. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Module Set Topology
open scoped unitInterval OnePoint

noncomputable section

variable {X E J : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype J] [DecidableEq J]

/-- A free homotopy transports a continuous orthonormal frame of
the full projection range from its first sphere to its second,
independently of the path traced by the basepoint. -/
theorem projectionSphereFrame_of_homotopic
    {x₀ : X} (P : BasedEuclideanProjectionFamily X E x₀ J)
    {f g : C(OnePoint ℂ, X)} (h : f.Homotopic g)
    (v : C(OnePoint ℂ, J → E)) (hv : ∀ z, Orthonormal ℝ (v z))
    (hSpan : ∀ z, Submodule.span ℝ (range (v z)) = (P.projector (f z)).toLinearMap.range) :
    ∃ w : C(OnePoint ℂ, J → E), (∀ z, Orthonormal ℝ (w z)) ∧
      ∀ z, Submodule.span ℝ (range (w z)) = (P.projector (g z)).toLinearMap.range := by
  obtain ⟨H⟩ := h
  let p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single (0 : Fin 3) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let E₀ := complexRoundSphereHomeomorph p (complexSphereHyperplaneCoordinates p)
  let S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let H' : C(I × S, X) := H.toContinuousMap.comp
    ⟨fun z => (z.1, E₀.symm z.2), continuous_fst.prodMk (E₀.symm.continuous.comp continuous_snd)⟩
  let P' : C(I × S, E →L[ℝ] E) := P.projector.comp H'
  let v' : C(S, J → E) := v.comp ⟨E₀.symm, E₀.symm.continuous⟩
  have hInit (z : S) (j : J) : P' (0, z) (v' z j) = v' z j := by
    change P.projector (H (0, E₀.symm z)) (v (E₀.symm z) j) = v (E₀.symm z) j
    rw [H.apply_zero]
    have hm : v (E₀.symm z) j ∈ (P.projector (f (E₀.symm z))).toLinearMap.range :=
      hSpan _ ▸ Submodule.subset_span (mem_range_self j)
    obtain ⟨w, hw⟩ := hm
    rw [← hw]
    exact P.idempotent _ _
  obtain ⟨W, hWO, hWF, _, _⟩ := continuous_orthonormal_frame_transport_of_projection_homotopy
    P' (fun z w => P.idempotent (H' z) w) v' (fun z => hv (E₀.symm z)) hInit
  let w : C(OnePoint ℂ, J → E) :=
    ⟨fun z => W (1, E₀ z), W.continuous.comp (continuous_const.prodMk E₀.continuous)⟩
  refine ⟨w, fun z => hWO (1, E₀ z), fun z => ?_⟩
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have he := hWF (1, E₀ z) j
    change P.projector (H (1, E₀.symm (E₀ z))) (w z j) = w z j at he
    rw [E₀.symm_apply_apply, H.apply_one] at he
    exact ⟨w z j, he⟩
  · change finrank ℝ (P.projector (g z)).toLinearMap.range ≤
      finrank ℝ (Submodule.span ℝ (range (W (1, E₀ z))))
    rw [P.rank, finrank_span_eq_card (hWO (1, E₀ z)).linearIndependent]

end

end Uniruledness.AbelianCover
