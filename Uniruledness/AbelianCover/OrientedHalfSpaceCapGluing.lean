import Uniruledness.AbelianCover.OrientedConnectedOverlap
import Uniruledness.AbelianCover.HalfSpaceOrientationReflection

/-! A cap with global interior coordinates can be oriented to match
the exterior on the connected overlap. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

universe u

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {M N : Type u} {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N]
  {d : ℕ} [NeZero d] [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace H N]
  {J : ModelWithCorners ℝ F H} [IsManifold (𝓡∂ d) ∞ M]

theorem halfSpace_positive_mem_interior {y : EuclideanHalfSpace d} (hy : 0 < y.val 0) :
    (𝓡∂ d) y ∈ interior (range (𝓡∂ d)) := by
  have hOpen : IsOpen {x : Euc d | 0 < x 0} := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ _)
  have hSub : {x : Euc d | 0 < x 0} ⊆ range (𝓡∂ d) := by
    intro x hx
    exact ⟨⟨x, le_of_lt hx⟩, rfl⟩
  exact interior_maximal hSub hOpen hy

set_option maxHeartbeats 9100000 in
/-- Choose the orientation of the global cap chart compatibly with
the exterior. The old smooth structures and the topological gluing
map determine a positive smooth atlas on the glued space. -/
theorem exists_positive_halfSpace_cap_gluing_atlas
    (hd : 1 < d) (hM : PositiveJacobianAtlas (𝓡∂ d) M)
    (C : PartialDiffeomorph J (𝓡∂ d) N (EuclideanHalfSpace d) ∞)
    (hC : C.source = univ) (hInt : C.target ⊆ {y | 0 < y.val 0})
    (e : OpenPartialHomeomorph M N) (hConn : IsConnected e.source)
    (he : ContMDiffOn (𝓡∂ d) J ∞ e e.source) (hei : ContMDiffOn J (𝓡∂ d) ∞ e.symm e.target) :
    ∃ T : PartialDiffeomorph J (𝓡∂ d) N (EuclideanHalfSpace d) ∞, ∃ hT : T.source = univ,
      T.target ⊆ {y | 0 < y.val 0} ∧
      letI := fullSourceChartedSpace T.toOpenPartialHomeomorph hT
      letI := openOverlapChartedSpace (E := EuclideanHalfSpace d) e
      IsManifold (𝓡∂ d) ∞ (OpenOverlapGlue e) ∧ PositiveJacobianAtlas (𝓡∂ d) (OpenOverlapGlue e) := by
  let I := 𝓡∂ d
  let K := 𝓘(ℝ, Euc d)
  let G : PartialDiffeomorph I J M N ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := he
      contMDiffOn_invFun := hei }
  let V := interiorAtlasPartialDiffeomorph (I := I)
    (chartedSpaceSelf_atlas.mpr (rfl : OpenPartialHomeomorph.refl (EuclideanHalfSpace d) = _))
  have hV (q : N) : C q ∈ V.source := by
    have hq : q ∈ C.source := hC.symm ▸ mem_univ q
    refine ⟨?_, halfSpace_positive_mem_interior (hInt (C.map_source hq))⟩
    rw [OpenPartialHomeomorph.extend_source]
    exact mem_univ _
  obtain ⟨p, hp⟩ := hConn.nonempty
  have hLoc : IsLocalDiffeomorphAt I K ∞ (I ∘ C ∘ e) p :=
    (G.isLocalDiffeomorphAt _ _ _ hp).comp _ _
      ((C.isLocalDiffeomorphAt _ _ _ (hC.symm ▸ mem_univ (e p))).comp _ _
        (V.isLocalDiffeomorphAt _ _ _ (hV (e p))))
  have hpInt : I.IsInteriorPoint p := by
    exact (hLoc.isInteriorPoint_iff (by simp)).mpr (BoundarylessManifold.isInteriorPoint (I := K))
  let a := chartAt (EuclideanHalfSpace d) p
  have ha : a ∈ atlas (EuclideanHalfSpace d) M := chart_mem_atlas _ _
  have hpA : p ∈ (interiorExtendedChart I a).source :=
    mem_interiorExtendedChart_source ha (mem_chart_source _ _) hpInt
  let u := a.extend I p
  let f := I ∘ C ∘ e ∘ (a.extend I).symm
  have hNZ : (fderiv ℝ f u).toLinearMap.det ≠ 0 :=
    coordinateJacobian_det_ne_zero_at_interior hLoc ha hpA
  have make (T : PartialDiffeomorph J I N (EuclideanHalfSpace d) ∞) (hT : T.source = univ)
      (hTI : T.target ⊆ {y | 0 < y.val 0})
      (hPos : 0 < (fderiv ℝ (I ∘ T ∘ e ∘ (a.extend I).symm) u).toLinearMap.det) :
      letI := fullSourceChartedSpace T.toOpenPartialHomeomorph hT
      letI := openOverlapChartedSpace (E := EuclideanHalfSpace d) e
      IsManifold I ∞ (OpenOverlapGlue e) ∧ PositiveJacobianAtlas I (OpenOverlapGlue e) := by
    obtain ⟨hFrom, hTo⟩ := fullSourceChartedSpace_contMDiff_id I T hT
    let := fullSourceChartedSpace T.toOpenPartialHomeomorph hT
    let : IsManifold I ∞ N := fullSourceChartedSpace_isManifold I T.toOpenPartialHomeomorph hT
    have hFwd : ContMDiffOn I I ∞ e e.source := hFrom.comp_contMDiffOn he
    have hInv : ContMDiffOn I I ∞ e.symm e.target := hei.comp hTo.contMDiffOn (fun _ h => h)
    have hInterior (y : EuclideanHalfSpace d) (hy : y ∈ T.toOpenPartialHomeomorph.target) :
        I y ∈ interior (range I) := halfSpace_positive_mem_interior (hTI hy)
    exact ⟨openOverlapGlue_isManifold_withCorners I e hFwd hInv,
      positiveJacobianAtlas_openOverlapGlue_of_connected_source I hM T.toOpenPartialHomeomorph hT
        e hConn.isPreconnected hInterior hFwd hInv a ha p hpA hp hPos⟩
  by_cases hPos : 0 < (fderiv ℝ f u).toLinearMap.det
  · exact ⟨C, hC, hInt, make C hC hInt hPos⟩
  · obtain ⟨R, L, hDet, hR, hFix⟩ := exists_halfSpace_orientation_reflection hd
    let T := C.trans R.toPartialDiffeomorph
    have hT : T.source = univ := by
      ext x
      change (x ∈ C.source ∧ C x ∈ R.toPartialDiffeomorph.source) ↔ x ∈ univ
      rw [hC, show R.toPartialDiffeomorph.source = univ from rfl]
      simp
    have hTI : T.target ⊆ {y | 0 < y.val 0} := by
      intro y hy
      have hCy : R.symm y ∈ C.target := hy.2
      have hr := congrArg (fun w : Euc d => w 0) (hR (R.symm y))
      change (R (R.symm y)).val 0 = L (R.symm y).val 0 at hr
      rw [R.apply_symm_apply, hFix] at hr
      change 0 < y.val 0
      rw [hr]
      exact hInt hCy
    have hEq : I ∘ T ∘ e ∘ (a.extend I).symm = L ∘ f := funext fun x => hR _
    have hDiff : DifferentiableAt ℝ f u := by
      by_contra hn
      exact hNZ (by rw [fderiv_zero_of_not_differentiableAt hn]; simp [NeZero.ne d])
    have hP : 0 < (fderiv ℝ (I ∘ T ∘ e ∘ (a.extend I).symm) u).toLinearMap.det := by
      rw [hEq, fderiv_comp _ L.differentiableAt hDiff, L.hasFDerivAt.fderiv]
      change 0 < (L.toLinearMap.comp (fderiv ℝ f u).toLinearMap).det
      rw [LinearMap.det_comp, hDet, neg_one_mul]
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hPos) hNZ)
    exact ⟨T, hT, hTI, make T hT hTI hP⟩

end

end Uniruledness.AbelianCover
