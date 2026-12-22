import Uniruledness.AbelianCover.HalfSpaceLocalInverseExtension
import Uniruledness.AbelianCover.HalfSpaceCoordinateJacobianComposition

/-!
# Ordinary smooth extensions of boundary chart changes
-/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev U (d : ℕ) := Fin d → ℝ
private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))
private abbrev H (d : ℕ) := EuclideanHalfSpace (d + 1)
private abbrev I (d : ℕ) := 𝓡∂ (d + 1)

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (H d) M] [IsManifold (I d) ∞ M]

/-- An actual boundary chart change admits an ordinary smooth local
extension across the coordinate hyperplane. -/
def HalfSpaceBoundaryExtensionAtlas (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (H d) M] : Prop :=
  ∀ (c e : OpenPartialHomeomorph M (H d)), c ∈ atlas (H d) M → e ∈ atlas (H d) M →
    ∀ w : E d, w ∈ halfSpaceCoordinateOverlap c e → w 0 = 0 →
      ∃ f : E d → E d, (∀ᶠ v in 𝓝 w, ContDiffAt ℝ ∞ f v) ∧
        halfSpaceCoordinateChange c e =ᶠ[𝓝[range (I d)] w] f

/-- In an actual atlas chart the genuine manifold boundary is exactly
the zero-coordinate face. -/
theorem halfSpaceBoundaryPoint_iff_chart_zero (c : OpenPartialHomeomorph M (H d))
    (hc : c ∈ atlas (H d) M) (x : M) (hx : x ∈ c.source) :
    (I d).IsBoundaryPoint x ↔ (I d (c x)) 0 = 0 := by
  have h : (I d).IsInteriorPoint x ↔ 0 < (I d (c x)) 0 := by
    rw [(I d).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) hc hx]
    have he : c.extend (I d) x ∈ interior (c.extend (I d)).target ↔ c.extend (I d) x ∈ interior (range (I d)) :=
      ⟨fun hz => c.interior_extend_target_subset_interior_range (I := I d) hz,
        c.mem_interior_extend_target (c.map_source hx)⟩
    rw [he, interior_range_modelWithCornersEuclideanHalfSpace]
    rfl
  rw [(I d).isBoundaryPoint_iff_not_isInteriorPoint, h]
  exact ⟨fun hn => le_antisymm (le_of_not_gt hn) (c x).property, fun hz hn => (ne_of_gt hn) hz⟩

/-- The ordinary extension of a boundary chart transition takes
the nearby zero face into the zero face. -/
theorem halfSpaceBoundaryExtension_eventually_zero (c e : OpenPartialHomeomorph M (H d))
    (hc : c ∈ atlas (H d) M) (he : e ∈ atlas (H d) M)
    (z : U d) (hw : realHalfSpaceConsLinearEquiv d (0, z) ∈ halfSpaceCoordinateOverlap c e)
    (f : E d → E d)
    (hEq : halfSpaceCoordinateChange c e =ᶠ[𝓝[range (I d)] (realHalfSpaceConsLinearEquiv d (0, z))] f) :
    ∀ᶠ y in 𝓝 z, f (realHalfSpaceConsLinearEquiv d (0, y)) 0 = 0 := by
  let L := realHalfSpaceConsLinearEquiv d
  let q (y : U d) := L (0, y)
  have hCont : Continuous q := L.continuous.comp (continuous_const.prodMk continuous_id)
  have hT : Tendsto q (𝓝 z) (𝓝[range (I d)] (q z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hCont.continuousAt, Filter.Eventually.of_forall ?_⟩
    intro y
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (show (0 : ℝ) ≤ 0 from le_rfl)
  have hO : ∀ᶠ v in 𝓝[range (I d)] (q z), v ∈ halfSpaceCoordinateOverlap c e :=
    halfSpaceCoordinateOverlap_mem_nhdsWithin c e (q z) hw
  filter_upwards [hT.eventually hEq, hT.eventually hO] with y hy hY
  have hSrc : c.symm ((I d).symm (q y)) ∈ c.source := c.map_target hY.1.1
  have hBoundary : (I d).IsBoundaryPoint (c.symm ((I d).symm (q y))) := by
    apply (halfSpaceBoundaryPoint_iff_chart_zero c hc _ hSrc).mpr
    rw [c.right_inv hY.1.1, (I d).right_inv hY.2]
    exact rfl
  rw [← hy]
  exact (halfSpaceBoundaryPoint_iff_chart_zero e he _ hY.1.2).mp hBoundary

set_option maxHeartbeats 14000000 in
/-- The ordinary extension has positive normal derivative: the
actual transition is invertible, preserves the zero hyperplane,
and maps the inward half-space to itself. -/
theorem halfSpaceBoundaryExtension_normal_derivative_pos (c e : OpenPartialHomeomorph M (H d))
    (hc : c ∈ atlas (H d) M) (he : e ∈ atlas (H d) M)
    (z : U d) (hw : realHalfSpaceConsLinearEquiv d (0, z) ∈ halfSpaceCoordinateOverlap c e)
    (f : E d → E d)
    (hSmooth : ∀ᶠ v in 𝓝 (realHalfSpaceConsLinearEquiv d (0, z)), ContDiffAt ℝ ∞ f v)
    (hEq : halfSpaceCoordinateChange c e =ᶠ[𝓝[range (I d)] (realHalfSpaceConsLinearEquiv d (0, z))] f) :
    0 < (fderiv ℝ f (realHalfSpaceConsLinearEquiv d (0, z)) (realHalfSpaceConsLinearEquiv d (1, 0))) 0 := by
  let L := realHalfSpaceConsLinearEquiv d
  let w := L (0, z)
  let D := fderiv ℝ f w
  let pr : E d →L[ℝ] ℝ := EuclideanSpace.proj 0
  let g (p : ℝ × U d) := f (L p) 0
  have hf := hSmooth.self_of_nhds
  have hAt : halfSpaceCoordinateChange c e w = f w := by
    exact hEq.self_of_nhdsWithin hw.2
  have hEqD : fderivWithin ℝ (halfSpaceCoordinateChange c e) (range (I d)) w = D := by
    rw [hEq.fderivWithin_eq hAt, (hf.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      ((I d).uniqueDiffOn w hw.2)]
  have hCompat := StructureGroupoid.compatible (contDiffGroupoid ∞ (I d)) hc he
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hCompat
  have hDiffCE : ContDiffOn ℝ ∞ (halfSpaceCoordinateChange c e) (halfSpaceCoordinateOverlap c e) := hCompat.1
  have hCompat' := StructureGroupoid.compatible (contDiffGroupoid ∞ (I d)) he hc
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hCompat'
  have hDiffEC : ContDiffOn ℝ ∞ (halfSpaceCoordinateChange e c) (halfSpaceCoordinateOverlap e c) := hCompat'.1
  have hNZ : D.toLinearMap.det ≠ 0 := by
    rw [← hEqD]
    exact halfSpaceCoordinateChange_det_ne_zero c e hDiffCE hDiffEC w hw
  have hZero := halfSpaceBoundaryExtension_eventually_zero c e hc he z hw f hEq
  have hTang (a : U d) : (D (L (0, a))) 0 = 0 := by
    let K : U d →L[ℝ] E d := L.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (U d))
    have hK : HasFDerivAt (fun y : U d => L (0, y)) K z := K.hasFDerivAt
    have hDer := (pr.hasFDerivAt.comp z ((hf.differentiableAt (by simp)).hasFDerivAt.comp z hK)).fderiv
    change fderiv ℝ (fun y : U d => f (L (0, y)) 0) z = _ at hDer
    have hE : (fun y : U d => f (L (0, y)) 0) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := hZero
    rw [hE.fderiv_eq, fderiv_fun_const] at hDer
    have h := DFunLike.congr_fun hDer a
    exact h.symm
  have hNormalNZ : (D (L (1, 0))) 0 ≠ 0 := by
    intro hN
    have hAll (v : E d) : (D v) 0 = 0 := by
      let u := L.symm v
      have hV : v = u.1 • L (1, 0) + L (0, u.2) := by
        rw [← map_smul, ← map_add]
        change v = L (u.1 * 1 + 0, u.1 • (0 : U d) + u.2)
        simp [u]
      rw [hV, map_add, map_smul]
      change u.1 * ((D (L (1, 0))) 0) + (D (L (0, u.2))) 0 = _
      rw [hN, hTang]
      ring
    let D' := D.toLinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hNZ)
    have hSurj : Surjective D := by
      intro y
      obtain ⟨v, hv⟩ := D'.surjective y
      refine ⟨v, ?_⟩
      change D.toLinearMap v = y
      rw [← LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr hNZ) v]
      exact hv
    obtain ⟨v, hv⟩ := hSurj (L (1, 0))
    have h := hAll v
    rw [hv, realHalfSpaceConsLinearEquiv_first] at h
    exact one_ne_zero h
  have hG : ∀ᶠ p in 𝓝 ((0, z) : ℝ × U d), ContDiffAt ℝ ∞ g p := by
    filter_upwards [L.continuous.continuousAt.eventually hSmooth] with p hp
    exact pr.contDiff.contDiffAt.comp p (hp.comp p L.contDiff.contDiffAt)
  have hDiv := radialDivision_eventually_smooth_scalar g z hG hZero
  have hDer := (pr.hasFDerivAt.comp (0, z) ((hf.differentiableAt (by simp)).hasFDerivAt.comp
    (0, z) L.hasFDerivAt)).fderiv
  change fderiv ℝ g (0, z) = _ at hDer
  have hNormal : radialDivision g (0, z) = (D (L (1, 0))) 0 := by
    rw [radialDivision_zero, hDer]
    rfl
  change 0 < (D (L (1, 0))) 0
  by_contra h
  have hNeg : radialDivision g (0, z) < 0 := by
    rw [hNormal]
    exact lt_of_le_of_ne (le_of_not_gt h) hNormalNZ
  have hMem : radialDivision g (0, z) ∈ Iio (0 : ℝ) := hNeg
  have hNear : ∀ᶠ p in 𝓝 ((0, z) : ℝ × U d), radialDivision g p < 0 :=
    hDiv.self_of_nhds.1.continuousAt.eventually (isOpen_Iio.eventually_mem hMem)
  let ray (t : ℝ) := (t, z)
  have hRayC : Continuous ray := continuous_id.prodMk continuous_const
  have hRay : Tendsto ray (𝓝[Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 ((0, z) : ℝ × U d)) :=
    hRayC.continuousAt.continuousWithinAt
  have hModel : Tendsto (L ∘ ray) (𝓝[Ioi (0 : ℝ)] (0 : ℝ)) (𝓝[range (I d)] w) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨L.continuous.continuousAt.tendsto.comp hRay, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ t
    exact (show 0 < t from ht).le
  have hClosure : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact (show (0 : ℝ) ≤ 0 from le_rfl)
  haveI : (𝓝[Ioi (0 : ℝ)] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hClosure
  have hFalse : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] (0 : ℝ), False := by
    filter_upwards [hRay.eventually hDiv, hRay.eventually hNear, hModel.eventually hEq, self_mem_nhdsWithin] with t hDiv' hNeg' hEq' ht
    have hP : 0 < t := ht
    have hValue : 0 ≤ g (ray t) := by
      change 0 ≤ f (L (ray t)) 0
      change halfSpaceCoordinateChange c e (L (ray t)) = f (L (ray t)) at hEq'
      rw [← hEq']
      have hr := halfSpaceCoordinateChange_mem_range c e (L (ray t))
      rw [range_modelWithCornersEuclideanHalfSpace] at hr
      exact hr
    rw [hDiv'.2] at hValue
    exact (not_le_of_gt (mul_neg_of_pos_of_neg hP hNeg')) hValue
  obtain ⟨_, hFalse'⟩ := hFalse.exists
  exact hFalse'

end

end Uniruledness.AbelianCover
