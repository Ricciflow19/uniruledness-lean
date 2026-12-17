import Uniruledness.AbelianCover.ConnectedJacobianSign
import Uniruledness.AbelianCover.FullSourceSmoothChart
import Uniruledness.AbelianCover.OpenOverlapManifold

/-! The Jacobian of a connected gluing overlap can be checked at one
point when one piece is covered by a single oriented chart. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

universe u

variable {E H : Type*} {M N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [Nonempty H] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M]

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

/-- For a smooth vector-space chart change, the two Jacobian
determinants are reciprocals. -/
theorem partialDiffeomorph_fderiv_det_symm_pos_iff
    (D : PartialDiffeomorph (J E) (J E) E E ∞) {x : E} (hx : x ∈ D.source) :
    0 < (fderiv ℝ D.symm (D x)).toLinearMap.det ↔ 0 < (fderiv ℝ D x).toLinearMap.det := by
  have hl : D.symm ∘ D =ᶠ[𝓝 x] id :=
    Filter.mem_of_superset (D.open_source.mem_nhds hx) (fun y hy => D.left_inv hy)
  have hDs : ContDiffOn ℝ ∞ D D.source := contMDiffOn_iff_contDiffOn.mp D.contMDiffOn_toFun
  have hDis : ContDiffOn ℝ ∞ D.symm D.target := contMDiffOn_iff_contDiffOn.mp D.contMDiffOn_invFun
  have hD := (hDs.contDiffAt (D.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hDi := (hDis.contDiffAt (D.open_target.mem_nhds (D.map_source hx))).differentiableAt (by simp)
  have hC := hl.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hDi hD, fderiv_id] at hC
  have hDet := congrArg ContinuousLinearMap.det hC
  change LinearMap.det ((fderiv ℝ D.symm (D x)).toLinearMap.comp (fderiv ℝ D x).toLinearMap) =
    LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) at hDet
  rw [LinearMap.det_comp, LinearMap.det_id] at hDet
  constructor
  · intro h
    by_contra! hn
    exact (mul_nonpos_of_nonneg_of_nonpos h.le hn).not_gt (hDet.symm ▸ zero_lt_one)
  · intro h
    by_contra! hn
    exact (mul_nonpos_of_nonpos_of_nonneg hn h.le).not_gt (hDet.symm ▸ zero_lt_one)

set_option maxHeartbeats 7600000 in
/-- The capped atlas is positive when a single mixed chart Jacobian
is positive. The overlap is assumed to lie in the model interiors. -/
theorem positiveJacobianAtlas_openOverlapGlue_of_connected_source
    [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (hM : PositiveJacobianAtlas I M)
    (b : OpenPartialHomeomorph N H) (hb : b.source = univ)
    (e : OpenPartialHomeomorph M N) (hConn : IsPreconnected e.source)
    (hInterior : ∀ y ∈ b.target, I y ∈ interior (range I)) :
    letI := fullSourceChartedSpace b hb
    ∀ (_he : ContMDiffOn I I ∞ e e.source) (_hei : ContMDiffOn I I ∞ e.symm e.target)
      (a : OpenPartialHomeomorph M H) (_ : a ∈ atlas H M) (p : M)
      (_ : p ∈ (interiorExtendedChart I a).source) (_ : p ∈ e.source),
      0 < (fderiv ℝ (I ∘ b ∘ e ∘ (a.extend I).symm) (a.extend I p)).toLinearMap.det →
      letI := openOverlapChartedSpace (E := H) e
      PositiveJacobianAtlas I (OpenOverlapGlue e) := by
  let := fullSourceChartedSpace b hb
  let : IsManifold I ∞ N := fullSourceChartedSpace_isManifold I b hb
  intro he hei a ha p hp hpe hPositive
  have hN := positiveJacobianAtlas_fullSourceChartedSpace I b hb
  have hba : b ∈ atlas H N := mem_singleton _
  have hNY (y : N) : I.IsInteriorPoint y := fullSourceChartedSpace_isInteriorPoint I b hb hInterior y
  let T : PartialDiffeomorph I I M N ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := he
      contMDiffOn_invFun := hei }
  let B := interiorAtlasPartialDiffeomorph (I := I) hba
  have hB (y : N) : y ∈ B.source :=
    mem_interiorExtendedChart_source hba (hb.symm ▸ mem_univ y) (hNY y)
  have hX : e.source ⊆ I.interior M := by
    intro x hx
    exact ((T.isLocalDiffeomorphAt _ _ _ hx).isInteriorPoint_iff (by simp)).mpr (hNY (e x))
  let f := I ∘ b ∘ e
  have hf : ContMDiffOn I (J E) ∞ f e.source :=
    B.contMDiffOn_toFun.comp he (fun x _ => hB (e x))
  have hLocal (x : M) (hx : x ∈ e.source) : IsLocalDiffeomorphAt I (J E) ∞ f x :=
    (T.isLocalDiffeomorphAt _ _ _ hx).comp _ _ (B.isLocalDiffeomorphAt _ _ _ (hB (e x)))
  have hF (c : OpenPartialHomeomorph M H) (hc : c ∈ atlas H M)
      (x : M) (hx : x ∈ e.source) (hcx : x ∈ (interiorExtendedChart I c).source) :
      0 < (fderiv ℝ (f ∘ (c.extend I).symm) (c.extend I x)).toLinearMap.det :=
    (coordinateJacobian_same_sign_on_connected hM e.open_source hConn hf hLocal hX
      a ha p ⟨hpe, hp⟩ c hc x ⟨hx, hcx⟩).mp hPositive
  have hForward (c : OpenPartialHomeomorph M H) (hc : c ∈ atlas H M) (u : E) (hu : u ∈ range I)
      (huC : I.symm u ∈ c.target) (huE : c.symm (I.symm u) ∈ e.source) :
      0 < (fderivWithin ℝ (I ∘ b ∘ e ∘ c.symm ∘ I.symm) (range I) u).toLinearMap.det := by
    let x := c.symm (I.symm u)
    have hcx : x ∈ (interiorExtendedChart I c).source :=
      mem_interiorExtendedChart_source hc (c.map_target huC) (hX huE)
    have hx : c.extend I x = u := by
      change I (c (c.symm (I.symm u))) = u
      rw [c.right_inv huC, I.right_inv hu]
    have hPos := hF c hc x huE hcx
    rw [hx] at hPos
    have hInteriorU : u ∈ interior (range I) := hx ▸ hcx.2
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hInteriorU)]
    exact hPos
  apply positiveJacobianAtlas_openOverlapGlue I e hM hN
  · intro c hc d hd u hu huC huE _
    have hd' : d = b := mem_singleton_iff.mp hd
    subst d
    exact hForward c hc u hu huC huE
  · intro c hc d hd u hu huC huE hdu
    have hc' : c = b := mem_singleton_iff.mp hc
    subst c
    let y := b.symm (I.symm u)
    let x := e.symm y
    let v := d.extend I x
    have hy : y ∈ e.target := huE
    have hxe : x ∈ e.source := e.map_target hy
    have hxD : x ∈ d.source := hdu
    have hDX := mem_interiorExtendedChart_source hd hxD (hX hxe)
    let D := interiorAtlasPartialDiffeomorph (I := I) hd
    let A := (D.symm.trans T).trans B
    have hv : v ∈ A.source := by
      have hvD : v ∈ D.target := D.map_source hDX
      have hvX : D.symm v = x := D.left_inv hDX
      refine ⟨⟨hvD, ?_⟩, ?_⟩
      · change D.symm v ∈ e.source
        rwa [hvX]
      · change e (D.symm v) ∈ B.source
        exact hB _
    have hAu : A v = u := by
      change I (b (e (D.symm v))) = u
      rw [show D.symm v = x from D.left_inv hDX]
      change I (b (e (e.symm y))) = u
      rw [e.right_inv hy]
      change I (b (b.symm (I.symm u))) = u
      rw [b.right_inv huC, I.right_inv hu]
    have hPos : 0 < (fderiv ℝ A v).toLinearMap.det := hF d hd x hxe hDX
    have hAPos := (partialDiffeomorph_fderiv_det_symm_pos_iff A hv).mpr hPos
    rw [hAu] at hAPos
    have hInteriorU : u ∈ interior (range I) := by
      have h := hInterior (I.symm u) huC
      rwa [I.right_inv hu] at h
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hInteriorU)]
    exact hAPos

end

end Uniruledness.AbelianCover
