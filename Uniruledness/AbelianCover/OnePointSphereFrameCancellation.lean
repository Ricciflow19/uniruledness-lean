import Uniruledness.AbelianCover.OnePointComplexProjectionObstruction
import Uniruledness.AbelianCover.LowHomotopySphere
import Uniruledness.AbelianCover.ContinuousOrthonormalProjectionFrames
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-! A trivial transverse line can be removed from a framed bundle
over a two-sphere if its orthogonal complement has rank at least
three. The unit section is homotopic to a constant unit vector. -/

namespace Uniruledness.AbelianCover

open Function InnerProductSpace Metric Set Submodule Topology
open scoped InnerProductSpace OnePoint unitInterval

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev CpxSphere := OnePoint ℂ

/-- A map from the complex one-point sphere to a sphere of dimension
at least three is homotopic to its value at infinity, relative to that
point. -/
theorem onePointComplex_sphere_homotopicRel_const
    (f : C(CpxSphere, Sphere E)) (hDim : 3 < Module.finrank ℝ E) :
    f.HomotopicRel (ContinuousMap.const _ (f ∞)) {∞} := by
  let p := onePointComplexGenLoop f rfl
  obtain ⟨H⟩ := sphere_genLoop_nullhomotopic_of_card_add_one_lt_finrank (f ∞) p (by simpa using hDim)
  let toCube : C(I × I, Fin 2 → I) := ⟨fun z => ![z.1, z.2], by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd⟩
  have hBd (z : I × I) (hz : unitSquareOnePointComplex z = ∞) :
      toCube z ∈ Cube.boundary (Fin 2) := by
    rcases z with ⟨s, t⟩
    rcases (unitSquareOnePointComplex_eq_infty_iff (s, t)).mp hz with h | h | h | h
    · exact ⟨0, Or.inl h⟩
    · exact ⟨0, Or.inr h⟩
    · exact ⟨1, Or.inl h⟩
    · exact ⟨1, Or.inr h⟩
  let F : C(I × (I × I), Sphere E) :=
    H.toHomotopy.toContinuousMap.comp ⟨fun z => (z.1, toCube z.2),
      continuous_fst.prodMk (toCube.continuous.comp continuous_snd)⟩
  have hInf (t : I) (z : I × I) (hz : unitSquareOnePointComplex z = ∞) : F (t, z) = f ∞ :=
    (H.prop' t (toCube z) (hBd z hz)).trans (GenLoop.boundary p _ (hBd z hz))
  let Q : C(I × (I × I), I × CpxSphere) :=
    ⟨fun z => (z.1, unitSquareOnePointComplex z.2),
      continuous_fst.prodMk (unitSquareOnePointComplex.continuous.comp continuous_snd)⟩
  have hQ : IsQuotientMap Q := by
    apply Q.continuous.isClosedMap.isQuotientMap Q.continuous
    rintro ⟨t, z⟩
    obtain ⟨w, rfl⟩ := unitSquareOnePointComplex_surjective z
    exact ⟨(t, w), rfl⟩
  have hFactor : FactorsThrough F Q := by
    rintro ⟨s, x⟩ ⟨t, y⟩ h
    have ht : s = t := congrArg Prod.fst h
    have hy : unitSquareOnePointComplex x = unitSquareOnePointComplex y := congrArg Prod.snd h
    subst t
    by_cases hx : unitSquareOnePointComplex x = ∞
    · exact (hInf s x hx).trans (hInf s y (hy.symm.trans hx)).symm
    · rw [unitSquareOnePointComplex_eq_of_ne_infty hy hx]
  let K := hQ.lift F hFactor
  have hK (t : I) (z : I × I) : K (t, unitSquareOnePointComplex z) = F (t, z) :=
    ContinuousMap.congr_fun (hQ.lift_comp F hFactor) (t, z)
  refine ⟨{ toFun := K
            continuous_toFun := K.continuous
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_
            prop' := fun t z hz => ?_ }⟩
  · obtain ⟨⟨s, t⟩, rfl⟩ := unitSquareOnePointComplex_surjective z
    rw [hK]
    exact H.apply_zero (toCube (s, t))
  · obtain ⟨w, rfl⟩ := unitSquareOnePointComplex_surjective z
    rw [hK]
    exact H.apply_one (toCube w)
  · have he : z = ∞ := mem_singleton_iff.mp hz
    subst z
    have h00 := (unitSquareOnePointComplex_eq_infty_iff (0, 0)).mpr (Or.inl rfl)
    change K (t, ∞) = f ∞
    rw [← h00, hK]
    exact (hInf t (0, 0) h00).trans (congrArg f h00).symm

variable {J : Type*} [Fintype J] [DecidableEq J]

set_option maxHeartbeats 3500000 in
/-- The orthogonal complement of a unit section in a trivial
Euclidean bundle over a two-sphere has a continuous orthonormal
frame if the complement has rank at least three. A chosen frame at
infinity can be retained. -/
theorem onePointComplex_orthogonal_complement_has_frame
    (u : C(CpxSphere, Sphere E)) (hDim : 3 < Module.finrank ℝ E)
    (hRank : Module.finrank ℝ E = Fintype.card J + 1)
    (f : J → E) (hf : Orthonormal ℝ f) (hMem : ∀ j, f j ∈ (ℝ ∙ (u ∞).val)ᗮ) :
    ∃ F : C(CpxSphere, J → E), F ∞ = f ∧ (∀ z, Orthonormal ℝ (F z)) ∧
      ∀ z, Submodule.span ℝ (range (F z)) = (ℝ ∙ (u z).val)ᗮ := by
  obtain ⟨H⟩ := onePointComplex_sphere_homotopicRel_const u hDim
  let s (z : I × CpxSphere) := (H.symm z).val
  let U (z : I × CpxSphere) := (ℝ ∙ s z)ᗮ
  have hProjection (z : I × CpxSphere) : (U z).starProjection = 1 - rankOne ℝ (s z) (s z) := by
    ext v
    change (ℝ ∙ s z)ᗮ.starProjection v = v - ⟪s z, v⟫_ℝ • s z
    rw [starProjection_orthogonal_val, starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere (H.symm z))]
  have hs : Continuous s := continuous_subtype_val.comp H.symm.continuous
  have hP : Continuous (fun z => (U z).starProjection) := by
    simp only [hProjection]
    exact continuous_const.sub (((rankOne ℝ).continuous.comp hs).clm_apply hs)
  have hIdem (z : I × CpxSphere) (v : E) :
      (U z).starProjection ((U z).starProjection v) = (U z).starProjection v :=
    DFunLike.congr_fun (U z).isIdempotentElem_starProjection v
  have hUstart (z : CpxSphere) : U (0, z) = (ℝ ∙ (u ∞).val)ᗮ := by
    change (ℝ ∙ (H.symm (0, z)).val)ᗮ = _
    rw [H.symm.apply_zero]
    rfl
  let S := Sphere (EuclideanSpace ℝ (Fin 3))
  let D : CpxSphere ≃ₜ S :=
    onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp [Complex.finrank_real_complex])
  let K : C(I × S, I × CpxSphere) :=
    ⟨fun z => (z.1, D.symm z.2), continuous_fst.prodMk (D.symm.continuous.comp continuous_snd)⟩
  let L : C(I × CpxSphere, I × S) :=
    ⟨fun z => (z.1, D z.2), continuous_fst.prodMk (D.continuous.comp continuous_snd)⟩
  have hKL (z : I × CpxSphere) : K (L z) = z := Prod.ext rfl (D.symm_apply_apply z.2)
  let P : C(I × S, E →L[ℝ] E) := ⟨fun z => (U (K z)).starProjection, hP.comp K.continuous⟩
  obtain ⟨M, hOrthoM, hFixedM, hStartM, hConstM⟩ :=
    continuous_orthonormal_frame_transport_of_projection_homotopy
      P (fun z => hIdem (K z)) (ContinuousMap.const _ f) (fun _ => hf)
      (fun z j => (U (0, D.symm z)).starProjection_eq_self_iff.mpr (by rw [hUstart]; exact hMem j))
  let F := M.comp L
  have hOrtho (z : I × CpxSphere) : Orthonormal ℝ (F z) := hOrthoM (L z)
  have hFixed (z : I × CpxSphere) (j : J) : (U z).starProjection (F z j) = F z j := by
    have h := hFixedM (L z) j
    change (U (K (L z))).starProjection (F z j) = F z j at h
    rwa [hKL z] at h
  have hStart (z : CpxSphere) : F (0, z) = f := hStartM (D z)
  have hConst (z : CpxSphere) (hz : ∀ t, (U (t, z)).starProjection = (U (0, z)).starProjection)
      (t : I) : F (t, z) = F (0, z) := by
    rw [hStart z]
    apply hConstM (D z) _ t
    intro t
    change (U (K (L (t, z)))).starProjection = (U (K (L (0, z)))).starProjection
    rw [hKL, hKL]
    exact hz t
  have hFin : Fact (Module.finrank ℝ E = Fintype.card J + 1) := ⟨hRank⟩
  have hFrame (z : I × CpxSphere) : Submodule.span ℝ (range (F z)) = U z := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact (U z).starProjection_eq_self_iff.mp (hFixed z j)
    · rw [finrank_span_eq_card (hOrtho z).linearIndependent]
      exact (finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere (H.symm z))).le
  let G := F.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  refine ⟨G, ?_, fun z => hOrtho (1, z), fun z => ?_⟩
  · change F (1, ∞) = f
    rw [hConst ∞ ?_ 1, hStart]
    intro t
    change (U (t, ∞)).starProjection = (U (0, ∞)).starProjection
    have h : H.symm (t, ∞) = u ∞ := H.symm.eq_fst t (mem_singleton _)
    have h0 : H.symm (0, ∞) = u ∞ := H.symm.eq_fst 0 (mem_singleton _)
    rw [hProjection, hProjection]
    change 1 - rankOne ℝ (H.symm (t, ∞)).val (H.symm (t, ∞)).val =
      1 - rankOne ℝ (H.symm (0, ∞)).val (H.symm (0, ∞)).val
    rw [h, h0]
  · change Submodule.span ℝ (range (F (1, z))) = (ℝ ∙ (u z).val)ᗮ
    rw [hFrame]
    change (ℝ ∙ (H.symm (1, z)).val)ᗮ = _
    rw [H.symm.apply_one]

end

end Uniruledness.AbelianCover
