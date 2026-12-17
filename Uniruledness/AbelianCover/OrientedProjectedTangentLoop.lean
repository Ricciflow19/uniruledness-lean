import Uniruledness.AbelianCover.OrientedTangentChartTransition
import Uniruledness.AbelianCover.ProjectedCircleFrame
import Uniruledness.AbelianCover.ImmersedTangentProjection

/-! Positive tangent-coordinate transitions ensure that projected
tangent frames along a closed curve have positive endpoint change. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {D H M F : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {J : ModelWithCorners ℝ D H} [IsManifold J ∞ M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private def projectedTangentCoordinates (e : M → F) (p x : M) : D →L[ℝ] F :=
  (mvfderiv J e x).comp (tangentChartLift («I» := J) p x)

private theorem projectedTangentCoordinates_continuousAt
    {e : M → F} (he : ContMDiff J 𝓘(ℝ, F) ∞ e) (p : M) :
    ContinuousAt (projectedTangentCoordinates (J := J) e p) p := by
  let T := inTangentCoordinates J 𝓘(ℝ, F) id e (mfderiv J 𝓘(ℝ, F) e) p
  have hT : ContMDiffAt J 𝓘(ℝ, D →L[ℝ] F) ∞ T p := (he p).mfderiv_const (by simp)
  apply hT.continuousAt.congr
  filter_upwards [(chartAt H p).open_source.mem_nhds (mem_chart_source H p)] with y hy
  have hOut : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) (e p)) (e y) =
      ContinuousLinearMap.id ℝ F := by
    rw [show ((extChartAt 𝓘(ℝ, F) (e p)) : F → F) = id from rfl, mfderiv_id]
    rfl
  change inTangentCoordinates J 𝓘(ℝ, F) id e (mfderiv J 𝓘(ℝ, F) e) p y = _
  rw [inTangentCoordinates_eq_mfderiv_comp_abuse (f := id) (g := e) (ϕ := mfderiv J 𝓘(ℝ, F) e)
    (x₀ := p) (x := y) hy (by simp), hOut]
  change (ContinuousLinearMap.id ℝ F).comp ((mvfderiv J e y).comp (tangentChartLift («I» := J) p y)) = _
  exact ContinuousLinearMap.id_comp _

private theorem projectedTangentCoordinates_injective_and_range
    {e : M → F} (heInj : ∀ x, Injective (mfderiv J 𝓘(ℝ, F) e x))
    {p x : M} (hx : x ∈ (extChartAt J p).source) :
    Injective (projectedTangentCoordinates (J := J) e p x) ∧
      (projectedTangentCoordinates (J := J) e p x).toLinearMap.range = (mvfderiv J e x).toLinearMap.range := by
  have hLeft : LeftInverse (tangentChartCoordinates («I» := J) p x) (tangentChartLift («I» := J) p x) :=
    fun v => DFunLike.congr_fun (tangentChartCoordinates_comp_lift p x hx) v
  have hRight : RightInverse (tangentChartCoordinates («I» := J) p x) (tangentChartLift («I» := J) p x) :=
    fun v => DFunLike.congr_fun (tangentChartLift_comp_coordinates p x hx) v
  exact ⟨(heInj x).comp hLeft.injective,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hRight.surjective)⟩

set_option maxHeartbeats 6000000 in
/-- A continuous tangent frame in a Euclidean immersion of a
positively oriented manifold returns around every loop with a
positive determinant of its endpoint change. -/
theorem projected_tangent_frame_endpoint_det_pos_of_positive_atlas
    (hOrient : PositiveJacobianAtlas J M)
    {e : M → F} (he : ContMDiff J 𝓘(ℝ, F) ∞ e)
    (heInj : ∀ x, Injective (mfderiv J 𝓘(ℝ, F) e x))
    (γ : C(I, M)) (hClosed : γ 0 = γ 1)
    (b : C(I, D →L[ℝ] F)) (hb : ∀ t, Injective (b t))
    (hB : ∀ t, (b t).toLinearMap.range = (mvfderiv J e (γ t)).toLinearMap.range)
    (R : D →L[ℝ] D) (hR : (b 1).comp R = b 0) :
    0 < R.toLinearMap.det := by
  let A (p : M) (t : I) := projectedTangentCoordinates (J := J) e p (γ t)
  let C (p : M) (t : I) := (euclideanGramLeftInverse (A p t)).comp (b t)
  let d (p : M) (t : I) := (C p t).toLinearMap.det
  have hA (p : M) (t : I) (hp : γ t ∈ (extChartAt J p).source) :
      Injective (A p t) ∧ (A p t).toLinearMap.range = (b t).toLinearMap.range := by
    rw [hB]
    exact projectedTangentCoordinates_injective_and_range heInj hp
  have hAC (p : M) (t : I) (hp : γ t ∈ (extChartAt J p).source) : (A p t).comp (C p t) = b t := by
    ext v
    exact apply_euclideanGramLeftInverse_of_mem_range (A p t) (hA p t hp).1
      ((hA p t hp).2.symm ▸ LinearMap.mem_range_self (b t).toLinearMap v)
  have hNZ (p : M) (t : I) (hp : γ t ∈ (extChartAt J p).source) : d p t ≠ 0 := by
    have hInj : Injective (C p t) := by
      intro u v huv
      apply hb t
      have hEq := congrArg (A p t) huv
      change ((A p t).comp (C p t)) u = ((A p t).comp (C p t)) v at hEq
      rwa [hAC p t hp] at hEq
    exact (LinearEquiv.ofBijective (C p t).toLinearMap
      ⟨hInj, LinearMap.surjective_of_injective hInj⟩).isUnit_det'.ne_zero
  have hPos (p q : M) (t : I) (hp : γ t ∈ (extChartAt J p).source) (hq : γ t ∈ (extChartAt J q).source) :
      0 < d p t ↔ 0 < d q t := by
    let T := (tangentChartCoordinates («I» := J) q (γ t)).comp (tangentChartLift («I» := J) p (γ t))
    have hT : 0 < T.toLinearMap.det := tangentChartTransition_det_pos hOrient hp hq
    have hAT : (A q t).comp T = A p t := by
      change ((mvfderiv J e (γ t)).comp (tangentChartLift q (γ t))).comp
        ((tangentChartCoordinates q (γ t)).comp (tangentChartLift p (γ t))) = _
      rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (tangentChartLift q (γ t)),
        tangentChartLift_comp_coordinates q (γ t) hq, ContinuousLinearMap.id_comp]
      rfl
    have hCT : C q t = T.comp (C p t) := by
      apply ContinuousLinearMap.ext
      intro v
      apply (hA q t hq).1
      change ((A q t).comp (C q t)) v = (((A q t).comp T).comp (C p t)) v
      rw [hAC q t hq, hAT, hAC p t hp]
    have hd : d q t = T.toLinearMap.det * d p t := by
      change (C q t).toLinearMap.det = _
      rw [hCT, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    rw [hd, mul_pos_iff_of_pos_left hT]
  have hLocal (t : I) : ContinuousAt (d (γ t)) t := by
    have hA' : ContinuousAt (A (γ t)) t :=
      (projectedTangentCoordinates_continuousAt he (γ t)).comp γ.continuous.continuousAt
    have hInj := (hA (γ t) t (mem_extChartAt_source _)).1
    have hGI : ContinuousAt (euclideanGramLeftInverse : (D →L[ℝ] F) → F →L[ℝ] D) (A (γ t) t) := by
      have hId : ContMDiffAt 𝓘(ℝ, D →L[ℝ] F) 𝓘(ℝ, D →L[ℝ] F) ∞ id (A (γ t) t) :=
        contMDiffAt_id
      exact (contMDiffAt_euclideanGramLeftInverse hId hInj).continuousAt
    have hC := (hGI.comp hA').clm_comp b.continuous.continuousAt
    exact ContinuousLinearMap.continuous_det.continuousAt.comp hC
  have hSource (t : I) : IsOpen (extChartAt J (γ t)).source := by
    rw [extChartAt_source]
    exact (chartAt H (γ t)).open_source
  let U : Set I := {t | 0 < d (γ t) t}
  have hUo : IsOpen U := isOpen_iff_mem_nhds.mpr fun t ht => by
    have hpos : 0 < d (γ t) t := ht
    filter_upwards [(hSource t).preimage γ.continuous |>.mem_nhds
      (mem_extChartAt_source (γ t)), (hLocal t).eventually (Ioi_mem_nhds hpos)] with s hs hds
    exact (hPos (γ t) (γ s) s hs (mem_extChartAt_source _)).mp hds
  have hUco : IsOpen Uᶜ := isOpen_iff_mem_nhds.mpr fun t ht => by
    have hneg : d (γ t) t < 0 := lt_of_le_of_ne (le_of_not_gt ht) (hNZ (γ t) t (mem_extChartAt_source _))
    filter_upwards [(hSource t).preimage γ.continuous |>.mem_nhds
      (mem_extChartAt_source (γ t)), (hLocal t).eventually (Iio_mem_nhds hneg)] with s hs hds
    exact fun h => hds.not_gt ((hPos (γ t) (γ s) s hs (mem_extChartAt_source _)).mpr h)
  have hSigns : 0 < d (γ 0) 0 ↔ 0 < d (γ 1) 1 := by
    change (0 : I) ∈ U ↔ (1 : I) ∈ U
    have hClosedU : IsClosed U := by simpa only [compl_compl] using hUco.isClosed_compl
    rcases isClopen_iff.mp ⟨hClosedU, hUo⟩ with h | h <;> simp [h]
  have hEnd : (C (γ 0) 1).comp R = C (γ 0) 0 := by
    have hAeq : A (γ 0) 1 = A (γ 0) 0 := by dsimp [A]; rw [← hClosed]
    change ((euclideanGramLeftInverse (A (γ 0) 1)).comp (b 1)).comp R =
      (euclideanGramLeftInverse (A (γ 0) 0)).comp (b 0)
    rw [ContinuousLinearMap.comp_assoc, hR, hAeq]
  have hDet : d (γ 1) 1 * R.toLinearMap.det = d (γ 0) 0 := by
    rw [← hClosed]
    exact (LinearMap.det_comp _ _).symm.trans (congrArg (fun L : D →L[ℝ] D => L.toLinearMap.det) hEnd)
  by_cases h : 0 < d (γ 0) 0
  · exact pos_of_mul_pos_left (show 0 < R.toLinearMap.det * d (γ 1) 1 by rwa [mul_comm, hDet]) (hSigns.mp h).le
  · have h' : d (γ 0) 0 < 0 := lt_of_le_of_ne (le_of_not_gt h) (hNZ (γ 0) 0 (mem_extChartAt_source _))
    have h'' : d (γ 1) 1 < 0 :=
      lt_of_le_of_ne (le_of_not_gt (fun k => h (hSigns.mpr k))) (hNZ (γ 1) 1 (mem_extChartAt_source _))
    exact pos_of_mul_neg_left (show R.toLinearMap.det * d (γ 1) 1 < 0 by rwa [mul_comm, hDet]) h''.le

end

end Uniruledness.AbelianCover
