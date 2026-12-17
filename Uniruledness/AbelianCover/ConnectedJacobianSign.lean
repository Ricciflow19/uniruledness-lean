import Uniruledness.AbelianCover.PositiveJacobianAtlas
import Uniruledness.AbelianCover.BoundarylessInteriorAtlas
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! A local diffeomorphism from an oriented manifold to its vector
model has a constant coordinate Jacobian sign on a connected domain. -/

namespace Uniruledness.AbelianCover

open Filter Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

/-- The interior part of an atlas chart is a partial
diffeomorphism to an open subset of the vector model. -/
def interiorAtlasPartialDiffeomorph {c : OpenPartialHomeomorph M H} (hc : c ∈ atlas H M) :
    PartialDiffeomorph I (J E) M E ∞ := by
  let C := interiorExtendedChart I c
  have hC := (contDiffGroupoid ∞ I).subset_maximalAtlas hc
  refine { toPartialEquiv := C.toPartialEquiv
           open_source := C.open_source
           open_target := C.open_target
           contMDiffOn_toFun := ?_
           contMDiffOn_invFun := ?_ }
  · have hSrc : C.source ⊆ c.source := fun x hx => c.extend_source (I := I) ▸ hx.1
    exact I.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hC).mono hSrc)
  · have hSub (y : E) (hy : y ∈ C.target) : y ∈ (c.extend I).target := hy.1
    have hRange (y : E) (hy : y ∈ C.target) : y ∈ range I := by
      have h := hSub y hy
      rw [c.extend_target] at h
      exact h.2
    have hTarget (y : E) (hy : y ∈ C.target) : I.symm y ∈ c.target := by
      have h := hSub y hy
      rw [c.extend_target] at h
      exact h.1
    exact (contMDiffOn_symm_of_mem_maximalAtlas hC).comp (I.contMDiffOn_symm.mono hRange) hTarget

omit [FiniteDimensional ℝ E] in
/-- The interior part of the chart covers each interior point in
the original chart source. -/
theorem mem_interiorExtendedChart_source {c : OpenPartialHomeomorph M H} (hc : c ∈ atlas H M)
    {x : M} (hCx : x ∈ c.source) (hInt : I.IsInteriorPoint x) :
    x ∈ (interiorExtendedChart I c).source := by
  have h := (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) hc hCx).mp hInt
  have hSub : (c.extend I).target ⊆ range I := by
    rw [c.extend_target]
    exact inter_subset_right
  exact ⟨(c.extend_source (I := I)).symm ▸ hCx, interior_mono hSub h⟩

private def coordinateJacobian (f : M → E) (c : OpenPartialHomeomorph M E) (x : M) : ℝ :=
  (fderiv ℝ (f ∘ c.symm) (c x)).toLinearMap.det

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem coordinateJacobian_continuousOn
    {f : M → E} {S : Set M} (hS : IsOpen S) (hf : ContMDiffOn I (J E) ∞ f S)
    (c : PartialDiffeomorph I (J E) M E ∞) :
    ContinuousOn (coordinateJacobian f c.toOpenPartialHomeomorph) (c.source ∩ S) := by
  let C := c.toOpenPartialHomeomorph
  let O := C.target ∩ C.symm ⁻¹' S
  have hO : IsOpen O := C.isOpen_inter_preimage_symm hS
  have hF : ContDiffOn ℝ ∞ (f ∘ C.symm) O :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp (c.contMDiffOn_invFun.mono inter_subset_left) (fun _ hx => hx.2))
  have hD := ContinuousLinearMap.continuous_det.comp_continuousOn
    (hF.continuousOn_fderiv_of_isOpen hO (by simp))
  exact hD.comp (C.continuousOn.mono inter_subset_left) (fun x hx => by
    refine ⟨C.map_source hx.1, ?_⟩
    change C.symm (C x) ∈ S
    rw [C.left_inv hx.1]
    exact hx.2)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem coordinateJacobian_eq_mul
    {f : M → E} {S : Set M} (hS : IsOpen S) (hf : ContMDiffOn I (J E) ∞ f S)
    (C D : PartialDiffeomorph I (J E) M E ∞)
    {x : M} (hx : x ∈ S) (hcx : x ∈ C.source) (hdx : x ∈ D.source) :
    let c := C.toOpenPartialHomeomorph
    let d := D.toOpenPartialHomeomorph
    coordinateJacobian f c x =
      coordinateJacobian f d x * (fderiv ℝ (d ∘ c.symm) (c x)).toLinearMap.det := by
  intro c d
  let O := d.target ∩ d.symm ⁻¹' S
  have hO : IsOpen O := d.isOpen_inter_preimage_symm hS
  have hF : ContDiffOn ℝ ∞ (f ∘ d.symm) O :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp (D.contMDiffOn_invFun.mono inter_subset_left) (fun _ hy => hy.2))
  let T := c.symm.trans d
  have hTx : c x ∈ T.source := ⟨c.map_source hcx, by
    change c.symm (c x) ∈ d.source
    rwa [c.left_inv hcx]⟩
  have hC : ContDiffOn ℝ ∞ (d ∘ c.symm) T.source :=
    contMDiffOn_iff_contDiffOn.mp (C.symm.trans D).contMDiffOn_toFun
  have hInner := (hC.contDiffAt (T.open_source.mem_nhds hTx)).differentiableAt (by simp)
  have hMap : (d ∘ c.symm) (c x) ∈ O := by
    change d (c.symm (c x)) ∈ O
    rw [c.left_inv hcx]
    exact ⟨d.map_source hdx, by rwa [mem_preimage, d.left_inv hdx]⟩
  have hOuter := (hF.contDiffAt (hO.mem_nhds hMap)).differentiableAt (by simp)
  have hGerm : f ∘ c.symm =ᶠ[𝓝 (c x)] (f ∘ d.symm) ∘ (d ∘ c.symm) := by
    filter_upwards [T.open_source.eventually_mem hTx] with y hy
    change f (c.symm y) = f (d.symm (d (c.symm y)))
    rw [d.left_inv (show c.symm y ∈ d.source from hy.2)]
  have hPoint : (d ∘ c.symm) (c x) = d x := congrArg d (c.left_inv hcx)
  unfold coordinateJacobian
  rw [hGerm.fderiv_eq, fderiv_comp _ hOuter hInner, hPoint]
  exact LinearMap.det_comp _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem coordinateJacobian_ne_zero
    {f : M → E} {x : M} (hf : IsLocalDiffeomorphAt I (J E) ∞ f x)
    (C : PartialDiffeomorph I (J E) M E ∞) (hcx : x ∈ C.source) :
    coordinateJacobian f C.toOpenPartialHomeomorph x ≠ 0 := by
  let c := C.toOpenPartialHomeomorph
  have hInv := C.symm.isLocalDiffeomorphAt _ _ _ (c.map_source hcx)
  have he : C.symm (c x) = x := c.left_inv hcx
  have hFC := hInv.comp (J E) E (show IsLocalDiffeomorphAt I (J E) ∞ f (C.symm (c x)) from he.symm ▸ hf)
  obtain ⟨L, hL⟩ := hFC.isInvertible_mfderiv (by simp)
  rw [mfderiv_eq_fderiv] at hL
  change L.toContinuousLinearMap = fderiv ℝ (f ∘ c.symm) (c x) at hL
  rw [coordinateJacobian, ← hL]
  exact isUnit_iff_ne_zero.mp L.toLinearEquiv.isUnit_det'

omit [FiniteDimensional ℝ E] in
/-- A local diffeomorphism into the vector model has a nonzero
Jacobian in any native coordinates at an interior point. -/
theorem coordinateJacobian_det_ne_zero_at_interior
    {f : M → E} {x : M} (hf : IsLocalDiffeomorphAt I (J E) ∞ f x)
    {c : OpenPartialHomeomorph M H} (hc : c ∈ atlas H M) (hcx : x ∈ (interiorExtendedChart I c).source) :
    (fderiv ℝ (f ∘ (c.extend I).symm) (c.extend I x)).toLinearMap.det ≠ 0 :=
  coordinateJacobian_ne_zero hf (interiorAtlasPartialDiffeomorph hc) hcx

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem interiorTransition_det_pos (hOrient : PositiveJacobianAtlas I M)
    {c d : OpenPartialHomeomorph M H} (hc : c ∈ atlas H M) (hd : d ∈ atlas H M)
    {x : M} (hcx : x ∈ (interiorExtendedChart I c).source)
    (hdx : x ∈ (interiorExtendedChart I d).source) :
    0 < (fderiv ℝ (interiorExtendedChart I d ∘ (interiorExtendedChart I c).symm)
      (interiorExtendedChart I c x)).toLinearMap.det := by
  have h₁ : x ∈ c.source := c.extend_source (I := I) ▸ hcx.1
  have h₂ : x ∈ d.source := d.extend_source (I := I) ▸ hdx.1
  have hInt : I (c x) ∈ interior (range I) := hcx.2
  have ht : I (c x) ∈ I.symm ⁻¹' (c.symm.trans d).source ∩ range I := by
    refine ⟨?_, mem_range_self (c x)⟩
    change I.symm (I (c x)) ∈ (c.symm.trans d).source
    rw [I.left_inv]
    refine ⟨c.map_source h₁, ?_⟩
    change c.symm (c x) ∈ d.source
    rwa [c.left_inv h₁]
  have h := hOrient c hc d hd (I (c x)) ht
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hInt)] at h
  exact h

set_option maxHeartbeats 5300000 in
omit [FiniteDimensional ℝ E] in
/-- In every oriented source chart the Jacobian has the same strict
sign as in any one source chart on the connected open domain. -/
theorem coordinateJacobian_same_sign_on_connected
    (hOrient : PositiveJacobianAtlas I M)
    {f : M → E} {S : Set M} (hS : IsOpen S) (hConn : IsPreconnected S)
    (hf : ContMDiffOn I (J E) ∞ f S) (hLocal : ∀ x ∈ S, IsLocalDiffeomorphAt I (J E) ∞ f x)
    (hInt : S ⊆ I.interior M) :
    ∀ c ∈ atlas H M, ∀ x ∈ S ∩ (interiorExtendedChart I c).source,
    ∀ d ∈ atlas H M, ∀ y ∈ S ∩ (interiorExtendedChart I d).source,
      (0 < (fderiv ℝ (f ∘ (c.extend I).symm) (c.extend I x)).toLinearMap.det ↔
       0 < (fderiv ℝ (f ∘ (d.extend I).symm) (d.extend I y)).toLinearMap.det) := by
  let e := interiorExtendedChart I (M := M)
  let P := {x ∈ S | ∃ c ∈ atlas H M, x ∈ (e c).source ∧ 0 < coordinateJacobian f (e c) x}
  let N := {x ∈ S | ∃ c ∈ atlas H M, x ∈ (e c).source ∧ coordinateJacobian f (e c) x < 0}
  have hPos : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, c, hc, hcx, h⟩
    have hDom := ((e c).open_source.inter hS).mem_nhds ⟨hcx, hx⟩
    have hNear := ((coordinateJacobian_continuousOn hS hf (interiorAtlasPartialDiffeomorph hc) x ⟨hcx, hx⟩).continuousAt hDom)
      (isOpen_Ioi.mem_nhds (show coordinateJacobian f (e c) x ∈ Ioi (0 : ℝ) from h))
    filter_upwards [hDom, hNear] with y hy hY
    exact ⟨hy.2, c, hc, hy.1, hY⟩
  have hNeg : IsOpen N := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, c, hc, hcx, h⟩
    have hDom := ((e c).open_source.inter hS).mem_nhds ⟨hcx, hx⟩
    have hNear := ((coordinateJacobian_continuousOn hS hf (interiorAtlasPartialDiffeomorph hc) x ⟨hcx, hx⟩).continuousAt hDom)
      (isOpen_Iio.mem_nhds (show coordinateJacobian f (e c) x ∈ Iio (0 : ℝ) from h))
    filter_upwards [hDom, hNear] with y hy hY
    exact ⟨hy.2, c, hc, hy.1, hY⟩
  have hCover : S ⊆ P ∪ N := by
    intro x hx
    let c := chartAt H x
    have hc : c ∈ atlas H M := chart_mem_atlas _ _
    have hcx : x ∈ (e c).source := mem_interiorExtendedChart_source hc (mem_chart_source _ _) (hInt hx)
    rcases (coordinateJacobian_ne_zero (hLocal x hx) (interiorAtlasPartialDiffeomorph hc) hcx).lt_or_gt with h | h
    · exact Or.inr ⟨hx, c, hc, hcx, h⟩
    · exact Or.inl ⟨hx, c, hc, hcx, h⟩
  have hDisj : Disjoint P N := by
    apply Set.disjoint_left.mpr
    rintro x ⟨hx, c, hc, hcx, hC⟩ ⟨_, d, hd, hdx, hD⟩
    have hDet := interiorTransition_det_pos hOrient hc hd hcx hdx
    have hMul : coordinateJacobian f (e c) x = coordinateJacobian f (e d) x *
        (fderiv ℝ (e d ∘ (e c).symm) (e c x)).toLinearMap.det :=
      coordinateJacobian_eq_mul hS hf (interiorAtlasPartialDiffeomorph hc)
        (interiorAtlasPartialDiffeomorph hd) hx hcx hdx
    rw [hMul] at hC
    exact (mul_neg_of_neg_of_pos hD hDet).not_gt hC
  have hForward (c : OpenPartialHomeomorph M H) (hc : c ∈ atlas H M) (x : M) (hx : x ∈ S ∩ (e c).source)
      (d : OpenPartialHomeomorph M H) (hd : d ∈ atlas H M) (y : M) (hy : y ∈ S ∩ (e d).source)
      (h : 0 < coordinateJacobian f (e c) x) : 0 < coordinateJacobian f (e d) y := by
    by_contra! hFail
    have hN : coordinateJacobian f (e d) y < 0 :=
      lt_of_le_of_ne hFail (coordinateJacobian_ne_zero (hLocal y hy.1) (interiorAtlasPartialDiffeomorph hd) hy.2)
    obtain ⟨z, _, hp, hn⟩ := hConn P N hPos hNeg hCover
      ⟨x, hx.1, hx.1, c, hc, hx.2, h⟩ ⟨y, hy.1, hy.1, d, hd, hy.2, hN⟩
    exact Set.disjoint_left.mp hDisj hp hn
  intro c hc x hx d hd y hy
  exact ⟨hForward c hc x hx d hd y hy, hForward d hd y hy c hc x hx⟩

end

end Uniruledness.AbelianCover
