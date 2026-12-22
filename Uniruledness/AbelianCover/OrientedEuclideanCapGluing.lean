import Uniruledness.AbelianCover.OrientedConnectedOverlap
import Uniruledness.AbelianCover.HalfSpaceOrientationReflection

/-! A global Euclidean cap chart can be oriented compatibly with the
exterior before gluing along a connected overlap. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (d : ℕ) := 𝓘(ℝ, Euc d)

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  {d : ℕ} [NeZero d] [ChartedSpace (Euc d) M] [ChartedSpace (Euc d) N] [IsManifold (J d) ∞ M]

set_option maxHeartbeats 9200000 in
/-- Reflect the cap chart if needed so that the gluing extends the
positive atlas on the exterior, with the same smooth overlap. -/
theorem exists_positive_euclidean_cap_gluing_atlas
    (hd : 1 < d) (hM : PositiveJacobianAtlas (J d) M)
    (C : PartialDiffeomorph (J d) (J d) N (Euc d) ∞) (hC : C.source = univ)
    (e : OpenPartialHomeomorph M N) (hConn : IsConnected e.source)
    (he : ContMDiffOn (J d) (J d) ∞ e e.source) (hei : ContMDiffOn (J d) (J d) ∞ e.symm e.target) :
    ∃ (T : PartialDiffeomorph (J d) (J d) N (Euc d) ∞) (hT : T.source = univ),
      let b := T.toOpenPartialHomeomorph
      letI := fullSourceChartedSpace b hT
      letI := fullSourceChartedSpace_isManifold (J d) b hT
      ∃ (he' : ContMDiffOn (J d) (J d) ∞ e e.source)
        (hei' : ContMDiffOn (J d) (J d) ∞ e.symm e.target),
        letI := openOverlapChartedSpace (E := Euc d) e
        letI := openOverlapGlue_isManifold e he' hei'
        PositiveJacobianAtlas (J d) (OpenOverlapGlue e) := by
  let I := J d
  let P : PartialDiffeomorph I I M N ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := he
      contMDiffOn_invFun := hei }
  obtain ⟨p, hp⟩ := hConn.nonempty
  have hLoc : IsLocalDiffeomorphAt I I ∞ (I ∘ C ∘ e) p := by
    change IsLocalDiffeomorphAt I I ∞ (C ∘ e) p
    exact (P.isLocalDiffeomorphAt _ _ _ hp).comp _ _
      (C.isLocalDiffeomorphAt _ _ _ (hC.symm ▸ mem_univ (e p)))
  let a := chartAt (Euc d) p
  have ha : a ∈ atlas (Euc d) M := chart_mem_atlas _ _
  have hpA : p ∈ (interiorExtendedChart I a).source :=
    mem_interiorExtendedChart_source ha (mem_chart_source _ _) (BoundarylessManifold.isInteriorPoint (I := I))
  let u := a.extend I p
  let f := I ∘ C ∘ e ∘ (a.extend I).symm
  have hNZ : (fderiv ℝ f u).toLinearMap.det ≠ 0 :=
    coordinateJacobian_det_ne_zero_at_interior hLoc ha hpA
  have make (T : PartialDiffeomorph I I N (Euc d) ∞) (hT : T.source = univ)
      (hPos : 0 < (fderiv ℝ (I ∘ T ∘ e ∘ (a.extend I).symm) u).toLinearMap.det) :
      let b := T.toOpenPartialHomeomorph
      letI := fullSourceChartedSpace b hT
      letI := fullSourceChartedSpace_isManifold I b hT
      ∃ (he' : ContMDiffOn I I ∞ e e.source) (hei' : ContMDiffOn I I ∞ e.symm e.target),
        letI := openOverlapChartedSpace (E := Euc d) e
        letI := openOverlapGlue_isManifold e he' hei'
        PositiveJacobianAtlas I (OpenOverlapGlue e) := by
    obtain ⟨hFrom, hTo⟩ := fullSourceChartedSpace_contMDiff_id I T hT
    let b := T.toOpenPartialHomeomorph
    let old : ChartedSpace (Euc d) N := inferInstance
    let new := fullSourceChartedSpace b hT
    let : ChartedSpace (Euc d) N := new
    let := fullSourceChartedSpace_isManifold I b hT
    have hFwd : ContMDiffOn I I ∞ e e.source :=
      @ContMDiff.comp_contMDiffOn ℝ _ _ _ _ _ _ I M _ _ _ _ _ _ I N _ _ _ _ _ _ I N _
        _ old new ∞ e id e.source hFrom he
    have hToOn := @ContMDiff.contMDiffOn ℝ _ _ _ _ _ _ I N _ new _ _ _ _ _ I N _ old
      id e.target ∞ hTo
    have hInv : ContMDiffOn I I ∞ e.symm e.target :=
      @ContMDiffOn.comp ℝ _ _ _ _ _ _ I N _ _ _ _ _ _ I N _ _ _ _ _ _ I M _
        new old _ id e.target ∞ e.target e.symm hei hToOn (fun _ h => h)
    have hInterior (y : Euc d) (_ : y ∈ b.target) :
        I y ∈ interior (range I) := by simp [I]
    exact ⟨hFwd, hInv, positiveJacobianAtlas_openOverlapGlue_of_connected_source I hM
      b hT e hConn.isPreconnected hInterior hFwd hInv a ha p hpA hp hPos⟩
  by_cases hPos : 0 < (fderiv ℝ f u).toLinearMap.det
  · exact ⟨C, hC, make C hC hPos⟩
  · obtain ⟨_, L, hDet, _, _⟩ := exists_halfSpace_orientation_reflection hd
    let D : Euc d ≃ₘ^∞⟮I, I⟯ Euc d :=
      { toEquiv := L.toEquiv
        contMDiff_toFun := L.contDiff.contMDiff
        contMDiff_invFun := L.symm.contDiff.contMDiff }
    let T := C.trans D.toPartialDiffeomorph
    have hT : T.source = univ := by
      ext x
      change (x ∈ C.source ∧ C x ∈ (univ : Set (Euc d))) ↔ x ∈ univ
      rw [hC]
      simp
    have hEq : I ∘ T ∘ e ∘ (a.extend I).symm = L ∘ f := rfl
    have hDiff : DifferentiableAt ℝ f u := by
      by_contra hn
      exact hNZ (by rw [fderiv_zero_of_not_differentiableAt hn]; simp [NeZero.ne d])
    have hP : 0 < (fderiv ℝ (I ∘ T ∘ e ∘ (a.extend I).symm) u).toLinearMap.det := by
      rw [hEq, fderiv_comp _ L.differentiableAt hDiff, L.hasFDerivAt.fderiv]
      change 0 < (L.toLinearMap.comp (fderiv ℝ f u).toLinearMap).det
      rw [LinearMap.det_comp, hDet, neg_one_mul]
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hPos) hNZ)
    exact ⟨T, hT, make T hT hP⟩

end

end Uniruledness.AbelianCover
