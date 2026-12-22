import Uniruledness.AbelianCover.OrthonormalProjectionFrameCoordinates

/-! The range projection of a constant-rank family of operators is
continuous. -/

namespace Uniruledness.AbelianCover

open Function Matrix Metric Module Set Submodule Topology
open scoped InnerProductSpace

noncomputable section

variable {X : Type*} [TopologicalSpace X]
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem gram_det_continuous {J : Type*} [Fintype J] [DecidableEq J] {v : X → J → E}
    (hv : Continuous v) : Continuous (fun x => (Matrix.gram ℝ (v x)).det) := by
  let F : X → Matrix J J ℝ := fun x => Matrix.of (fun i j => ⟪v x i, v x j⟫_ℝ)
  have hf : Continuous F := continuous_pi fun i => continuous_pi fun j =>
    (continuous_pi_iff.mp hv i).inner (continuous_pi_iff.mp hv j)
  exact hf.matrix_det

/-- An operator-norm continuous family of constant finite rank has
a continuous family of orthogonal projections onto its ranges. -/
theorem continuous_starProjection_range_of_constant_rank (T : C(X, D →L[ℝ] E)) (r : ℕ)
    (hRank : ∀ x, Module.finrank ℝ (T x).toLinearMap.range = r) :
    Continuous (fun x => ((T x).toLinearMap.range).starProjection) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let V := (T x₀).toLinearMap.range
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr (hRank x₀))
  have hLift (j : Fin r) : ∃ v : D, T x₀ v = (b j).val := (b j).property
  let a (j : Fin r) := (hLift j).choose
  let v (x : X) (j : Fin r) := T x (a j)
  have hv : Continuous v := continuous_pi fun j => T.continuous.clm_apply continuous_const
  have hBase : Orthonormal ℝ (v x₀) := by
    have h := b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
    have hEq : V.subtypeₗᵢ ∘ b = v x₀ := funext (fun j => (hLift j).choose_spec.symm)
    rwa [hEq] at h
  let U := {x | (Matrix.gram ℝ (v x)).det ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (gram_det_continuous hv) continuous_const
  have hx : x₀ ∈ U := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hBase.linearIndependent
  have hLI (x : U) : LinearIndependent ℝ (v x.val) :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mp x.property
  let w (x : U) := gramNormalizeFrame (v x.val)
  have hW : Continuous w := continuous_gramNormalizeFrame (hv.comp continuous_subtype_val) hLI
  have hO (x : U) : Orthonormal ℝ (w x) := gramNormalizeFrame_orthonormal (hLI x)
  have hSpan (x : U) : Submodule.span ℝ (range (w x)) = (T x.val).toLinearMap.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem _ _ ⟨a i, rfl⟩
    · rw [hRank, finrank_span_eq_card (hO x).linearIndependent, Fintype.card_fin]
  have hLocal : Continuous (fun x : U => ((T x.val).toLinearMap.range).starProjection) := by
    have hMatch (x : U) : ((T x.val).toLinearMap.range).starProjection =
        ∑ i, InnerProductSpace.rankOne ℝ (w x i) (w x i) := by
      rw [← hSpan x]
      exact orthonormalFrame_starProjection_eq_sum (hO x)
    simp_rw [hMatch]
    apply continuous_finsetSum
    intro i _
    have hw := continuous_pi_iff.mp hW i
    exact ((InnerProductSpace.rankOne ℝ).continuous.comp hw).clm_apply hw
  have hc : ContinuousOn (fun x => ((T x).toLinearMap.range).starProjection) U :=
    continuousOn_iff_continuous_domRestrict.mpr hLocal
  exact hc.continuousAt (hU.mem_nhds hx)

end

end Uniruledness.AbelianCover
