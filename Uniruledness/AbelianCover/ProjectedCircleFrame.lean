import Uniruledness.AbelianCover.RotationalClutchingFrame
import Uniruledness.AbelianCover.ContinuousOrthonormalProjectionFrames
import Uniruledness.AbelianCover.OrthonormalProjectionFrameCoordinates
import Mathlib.Analysis.InnerProductSpace.NormDet

/-! Continuous projected bundles on an interval have orthonormal
frames. A positively oriented endpoint change closes such a frame
up over the circle. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped unitInterval InnerProductSpace

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A continuous path of finite-rank projections has continuous
orthonormal coordinates in the ranges. -/
theorem exists_isometric_projection_frame_on_interval
    (P : C(I, F →L[ℝ] F)) (hP : ∀ t u, P t (P t u) = P t u)
    (n : ℕ) (hRank : ∀ t, finrank ℝ (P t).range = n) :
    ∃ b : C(I, Euc n →L[ℝ] F), (∀ t, Isometry (b t)) ∧
      ∀ t, (b t).toLinearMap.range = (P t).range := by
  let S := (P 0).range
  let b₀ : OrthonormalBasis (Fin n) ℝ S :=
    (stdOrthonormalBasis ℝ S).reindex (finCongr (hRank 0))
  let frame₀ : Fin n → F := fun i => (b₀ i : F)
  have hOrtho₀ : Orthonormal ℝ frame₀ := b₀.orthonormal.comp_linearIsometry S.subtypeₗᵢ
  let P' : C(I × Unit, F →L[ℝ] F) := P.comp ⟨Prod.fst, continuous_fst⟩
  obtain ⟨f, hf, hFix, _, _⟩ := continuous_orthonormal_frame_transport_of_projection_homotopy
    P' (fun z u => hP z.1 u) (ContinuousMap.const Unit frame₀) (fun _ => hOrtho₀)
    (fun _ i => by
      obtain ⟨v, hv⟩ := (b₀ i).property
      change P 0 (b₀ i : F) = (b₀ i : F)
      rw [← hv]
      exact hP 0 v)
  let v : C(I, Fin n → F) := f.comp ⟨fun t => (t, ()), continuous_id.prodMk continuous_const⟩
  have hv (t : I) : Orthonormal ℝ (v t) := hf (t, ())
  have hSpan (t : I) : Submodule.span ℝ (range (v t)) = (P t).range := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨v t i, hFix (t, ()) i⟩
    · rw [finrank_span_eq_card (hv t).linearIndependent, hRank]
      simp
  let bStd := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let Φ : (Fin n → F) →ₗ[ℝ] (Euc n →L[ℝ] F) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (bStd.constr ℝ).toLinearMap
  let b : C(I, Euc n →L[ℝ] F) := ⟨Φ ∘ v, Φ.toContinuousLinearMap.continuous.comp v.continuous⟩
  have he (t : I) : b t = (orthonormalFrameSynthesis (v t) (hv t)).toContinuousLinearMap := by
    apply ContinuousLinearMap.coe_injective
    apply bStd.ext
    intro i
    change (bStd.constr ℝ (v t)) (bStd i) = orthonormalFrameSynthesis (v t) (hv t) (bStd i)
    rw [bStd.constr_basis, orthonormalFrameSynthesis_apply]
    simp [bStd, ite_smul]
  refine ⟨b, fun t => he t ▸ (orthonormalFrameSynthesis (v t) (hv t)).isometry, ?_⟩
  intro t
  rw [he, ← hSpan]
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    exact orthonormalFrameSynthesis_mem_span (v t) (hv t) x
  · intro hu
    refine ⟨WithLp.toLp 2 (fun j => ⟪v t j, u⟫_ℝ), ?_⟩
    exact orthonormalFrameSynthesis_inner (v t) (hv t) u hu

/-- An oriented rank-(n) projection over the circle has a
continuous isometric frame. The orientation hypothesis is expressed
by positivity of the unique endpoint change for an interval frame. -/
theorem exists_isometric_projection_frame_on_circle
    (P : C(AddCircle (1 : ℝ), F →L[ℝ] F)) (hP : ∀ t u, P t (P t u) = P t u)
    (n : ℕ) (hn : 1 < n) (hRank : ∀ t, finrank ℝ (P t).range = n)
    (hOrientation : ∀ b : C(I, Euc n →L[ℝ] F), (∀ t, Isometry (b t)) →
      (∀ t, (b t).toLinearMap.range = (P (unitIntervalCircle t)).range) →
      ∀ R : Euc n →L[ℝ] Euc n, (b 1).comp R = b 0 → 0 < R.toLinearMap.det) :
    ∃ B : C(AddCircle (1 : ℝ), Euc n →L[ℝ] F), (∀ t, Isometry (B t)) ∧
      ∀ t, (B t).toLinearMap.range = (P t).range := by
  obtain ⟨b, hb, hB⟩ := exists_isometric_projection_frame_on_interval (P.comp unitIntervalCircle)
    (fun t u => hP (unitIntervalCircle t) u) n (fun t => hRank (unitIntervalCircle t))
  have hClosed : unitIntervalCircle 0 = unitIntervalCircle 1 := by
    change ((0 : ℝ) : AddCircle (1 : ℝ)) = ((1 : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]
  have hRange : (b 0).toLinearMap.range = (b 1).toLinearMap.range := by
    rw [hB, hB]
    change (P (unitIntervalCircle 0)).range = (P (unitIntervalCircle 1)).range
    rw [hClosed]
  let h := LinearEquiv.ofInjective (b 1).toLinearMap (hb 1).injective
  let R : Euc n →L[ℝ] Euc n :=
    (h.symm.toLinearMap.comp ((b 0).toLinearMap.codRestrict _ fun x => hRange ▸ LinearMap.mem_range_self _ x)).toContinuousLinearMap
  have hR : (b 1).comp R = b 0 := by
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg Subtype.val (h.apply_symm_apply ⟨b 0 x, hRange ▸ LinearMap.mem_range_self _ x⟩)
  have hIso : Isometry R := by
    apply (AddMonoidHomClass.isometry_iff_norm R).mpr
    intro x
    calc
      ‖R x‖ = ‖b 1 (R x)‖ := ((hb 1).norm_map_of_map_zero (map_zero (b 1)) _).symm
      _ = ‖b 0 x‖ := congrArg norm (DFunLike.congr_fun hR x)
      _ = ‖x‖ := (hb 0).norm_map_of_map_zero (map_zero (b 0)) _
  have hDet : R.toLinearMap.det = 1 := by
    let L : Euc n →ₗᵢ[ℝ] Euc n := ⟨R.toLinearMap, hIso.norm_map_of_map_zero (map_zero R)⟩
    have hd : |R.toLinearMap.det| = 1 := by
      rw [← LinearMap.normDet_eq_abs_det]
      exact L.normDet_eq_one
    rwa [abs_of_pos (hOrientation b hb hB R hR)] at hd
  have hDim : 1 < Module.rank ℝ (Euc n) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  let u : sphere (0 : Euc n) 1 := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by
    rw [mem_sphere_zero_iff_norm]
    simp⟩
  obtain ⟨B, hIsoB, hRangeB⟩ := exists_circle_frame_of_rotational_clutching hDim u b hb ⟨R, hIso, hDet⟩ hR
  refine ⟨B, hIsoB, ?_⟩
  intro t
  obtain ⟨s, rfl⟩ := unitIntervalCircle_surjective t
  exact (hRangeB s).trans (hB s)

end

end Uniruledness.AbelianCover
