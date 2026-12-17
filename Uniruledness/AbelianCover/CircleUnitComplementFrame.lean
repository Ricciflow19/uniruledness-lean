import Uniruledness.AbelianCover.CircleNullHomotopy
import Uniruledness.AbelianCover.ProjectionHomotopyFrameTransfer
import Uniruledness.AbelianCover.SimplyConnectedSphere

/-! The orthogonal complement of a continuous unit section of a
trivial Euclidean bundle over the circle has an orthonormal frame
in rank at least two. -/

namespace Uniruledness.AbelianCover

open Function InnerProductSpace Metric Module Set Submodule Topology
open scoped unitInterval InnerProductSpace

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private abbrev T := AddCircle (1 : ℝ)

/-- The complement of a unit section over the circle has a frame
when the sphere of unit vectors is simply connected. -/
theorem circle_unit_complement_has_frame
    (u : C(T, sphere (0 : E) 1)) {r : ℕ} (hr : 1 < r)
    (hRank : finrank ℝ E = r + 1) :
    ∃ n : C(T, Fin r → E), (∀ t, Orthonormal ℝ (n t)) ∧
      ∀ t, Submodule.span ℝ (range (n t)) = (ℝ ∙ (u t).val)ᗮ := by
  letI : Fact (finrank ℝ E = r + 1) := ⟨hRank⟩
  letI : SimplyConnectedSpace (sphere (0 : E) 1) := simplyConnectedSpace_unitSphere hr (u 0)
  obtain ⟨H⟩ := additiveCircle_homotopicRel_const_of_simplyConnected u
  let W (p : I × T) := (ℝ ∙ (H.symm p).val)ᗮ
  have hProj (p : I × T) : (W p).starProjection = 1 - rankOne ℝ (H.symm p).val (H.symm p).val := by
    ext v
    change (ℝ ∙ (H.symm p).val)ᗮ.starProjection v =
      v - ⟪(H.symm p).val, v⟫_ℝ • (H.symm p).val
    rw [starProjection_orthogonal_val, starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere (H.symm p))]
  have hS : Continuous (fun p : I × T => (H.symm p).val) :=
    continuous_subtype_val.comp H.symm.continuous
  have hP : Continuous (fun p : I × T => (W p).starProjection) := by
    simp only [hProj]
    exact continuous_const.sub (((rankOne ℝ).continuous.comp hS).clm_apply hS)
  let S := (ℝ ∙ (u 0).val)ᗮ
  have hSrank : finrank ℝ S = r := finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere (u 0))
  let b : OrthonormalBasis (Fin r) ℝ S := (stdOrthonormalBasis ℝ S).reindex (finCongr hSrank)
  let b₀ : Fin r → E := fun j => (b j).val
  have h₀ (p : T) : W (0, p) = S := by
    change (ℝ ∙ (H.symm (0, p)).val)ᗮ = _
    rw [H.symm.apply_zero]
    rfl
  let D := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  let B : C(I × Circle, I × T) :=
    ⟨fun p => (p.1, D.symm p.2), continuous_fst.prodMk (D.symm.continuous.comp continuous_snd)⟩
  let P : C(I × Circle, E →L[ℝ] E) := ⟨fun p => (W (B p)).starProjection, hP.comp B.continuous⟩
  obtain ⟨n, hon, hfix, _, _⟩ := continuous_orthonormal_frame_transport_of_projection_homotopy P
    (fun p v => DFunLike.congr_fun (W (B p)).isIdempotentElem_starProjection v)
    (ContinuousMap.const _ b₀) (fun _ => b.orthonormal.comp_linearIsometry S.subtypeₗᵢ)
    (fun p j => (W (0, D.symm p)).starProjection_eq_self_iff.mpr (by rw [h₀]; exact (b j).property))
  let frame := n.comp ⟨fun t => (1, D t), continuous_const.prodMk D.continuous⟩
  refine ⟨frame, fun t => hon (1, D t), fun t => ?_⟩
  have hEnd : W (B (1, D t)) = (ℝ ∙ (u t).val)ᗮ := by
    change (ℝ ∙ (H.symm (1, D.symm (D t))).val)ᗮ = _
    rw [D.symm_apply_apply, H.symm.apply_one]
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro w ⟨j, rfl⟩
    rw [← hEnd]
    exact (W (B (1, D t))).starProjection_eq_self_iff.mp (hfix (1, D t) j)
  · change finrank ℝ ((ℝ ∙ (u t).val)ᗮ : Submodule ℝ E) ≤ finrank ℝ (Submodule.span ℝ (range (n (1, D t))))
    rw [finrank_span_eq_card (hon (1, D t)).linearIndependent]
    letI : Fact (finrank ℝ E = Fintype.card (Fin r) + 1) := ⟨by simpa using hRank⟩
    exact (finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere (u t))).le

/-- A distinguished unit line can be removed from any continuously
framed bundle over the circle while retaining a continuous
orthonormal frame of its orthogonal complement. -/
theorem circle_frame_cancel_unit_line
    (A : C(T, E →L[ℝ] F)) (hA : ∀ t, Isometry (A t))
    (u : C(T, sphere (0 : F) 1)) (hu : ∀ t, (u t).val ∈ (A t).toLinearMap.range)
    {r : ℕ} (hr : 1 < r) (hRank : finrank ℝ E = r + 1) :
    ∃ n : C(T, Fin r → F), (∀ t, Orthonormal ℝ (n t)) ∧ ∀ t,
      Submodule.span ℝ (range (n t)) = (A t).toLinearMap.range ⊓ (ℝ ∙ (u t).val)ᗮ := by
  let v (t : T) : E := (A t).adjoint (u t).val
  have hv (t : T) : A t (v t) = (u t).val := by
    obtain ⟨x, hx⟩ := hu t
    have hL := (A t).isometry_iff_adjoint_comp_self.mp (hA t)
    have hLeft := DFunLike.congr_fun hL x
    change (A t).adjoint (A t x) = x at hLeft
    change A t ((A t).adjoint (u t).val) = (u t).val
    calc
      A t ((A t).adjoint (u t).val) = A t ((A t).adjoint (A t x)) :=
        congrArg (fun q => A t ((A t).adjoint q)) hx.symm
      _ = A t x := congrArg (A t) hLeft
      _ = (u t).val := hx
  have hvNorm (t : T) : ‖v t‖ = 1 := by
    rw [← (hA t).norm_map_of_map_zero (map_zero (A t)), hv]
    exact norm_eq_of_mem_sphere (u t)
  let w : C(T, sphere (0 : E) 1) :=
    ⟨fun t => ⟨v t, mem_sphere_zero_iff_norm.mpr (hvNorm t)⟩,
      ((((ContinuousLinearMap.adjoint : (E →L[ℝ] F) ≃ₗᵢ[ℝ] (F →L[ℝ] E)).continuous).comp A.continuous).clm_apply
        (continuous_subtype_val.comp u.continuous)).subtype_mk _⟩
  obtain ⟨n, hon, hSpan⟩ := circle_unit_complement_has_frame w hr hRank
  let out : C(T, Fin r → F) := ⟨fun t j => A t (n t j),
    continuous_pi fun j => A.continuous.clm_apply ((continuous_apply j).comp n.continuous)⟩
  have hOrtho (t : T) : Orthonormal ℝ (out t) := by
    let L : E →ₗᵢ[ℝ] F := ⟨(A t).toLinearMap, (hA t).norm_map_of_map_zero (map_zero (A t))⟩
    exact (hon t).comp_linearIsometry L
  refine ⟨out, hOrtho, fun t => ?_⟩
  change Submodule.span ℝ (range ((A t).toLinearMap ∘ n t)) = _
  rw [range_comp, ← Submodule.map_span, hSpan]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨LinearMap.mem_range_self _ y, ?_⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hy
    have hAd := ((A t).inner_map_map_iff_adjoint_comp_self.mpr ((A t).isometry_iff_adjoint_comp_self.mp (hA t))) y (v t)
    change ⟪y, v t⟫_ℝ = 0 at h
    exact (congrArg (fun w => ⟪A t y, w⟫_ℝ) (hv t).symm).trans (hAd.trans h)
  · rintro ⟨⟨y, rfl⟩, hy⟩
    refine ⟨y, ?_, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    have hy' := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hy
    have hAd := ((A t).inner_map_map_iff_adjoint_comp_self.mpr ((A t).isometry_iff_adjoint_comp_self.mp (hA t))) y (v t)
    change ⟪y, v t⟫_ℝ = 0
    exact hAd.symm.trans ((congrArg (fun w => ⟪A t y, w⟫_ℝ) (hv t)).trans hy')

end

end Uniruledness.AbelianCover
