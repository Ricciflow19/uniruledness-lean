import Uniruledness.AbelianCover.PositiveJacobianAtlas
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Composition and inverse Jacobians of actual half-space charts
-/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X]

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev H (n : ℕ) [NeZero n] := EuclideanHalfSpace n

variable {n : ℕ} [NeZero n]

/-- The ordinary model extension of a chart transition. -/
def halfSpaceCoordinateChange (c d : OpenPartialHomeomorph X (H n)) : E n → E n :=
  (𝓡∂ n) ∘ (c.symm.trans d) ∘ (𝓡∂ n).symm

/-- The actual domain of the ordinary model transition. -/
def halfSpaceCoordinateOverlap (c d : OpenPartialHomeomorph X (H n)) : Set (E n) :=
  (𝓡∂ n).symm ⁻¹' (c.symm.trans d).source ∩ range (𝓡∂ n)

/-- The overlap is a neighborhood in the model half-space. -/
theorem halfSpaceCoordinateOverlap_mem_nhdsWithin (c d : OpenPartialHomeomorph X (H n)) (w : E n)
    (hw : w ∈ halfSpaceCoordinateOverlap c d) :
    halfSpaceCoordinateOverlap c d ∈ 𝓝[range (𝓡∂ n)] w := by
  have h := (𝓡∂ n).continuous_symm.continuousAt.eventually ((c.symm.trans d).open_source.eventually_mem hw.1)
  exact Filter.inter_mem (show (𝓡∂ n).symm ⁻¹' (c.symm.trans d).source ∈ 𝓝[range (𝓡∂ n)] w from
    h.filter_mono nhdsWithin_le_nhds) self_mem_nhdsWithin

theorem halfSpaceCoordinateChange_contDiffWithinAt_range (c d : OpenPartialHomeomorph X (H n))
    (h : ContDiffOn ℝ ∞ (halfSpaceCoordinateChange c d) (halfSpaceCoordinateOverlap c d))
    (w : E n) (hw : w ∈ halfSpaceCoordinateOverlap c d) :
    ContDiffWithinAt ℝ ∞ (halfSpaceCoordinateChange c d) (range (𝓡∂ n)) w :=
  (h w hw).mono_of_mem_nhdsWithin (halfSpaceCoordinateOverlap_mem_nhdsWithin c d w hw)

theorem halfSpaceCoordinateChange_mem_range (c d : OpenPartialHomeomorph X (H n)) (w : E n) :
    halfSpaceCoordinateChange c d w ∈ range (𝓡∂ n) :=
  mem_range_self _

/-- On a genuine overlap the second chart has the same underlying
manifold point as the first one. -/
theorem halfSpaceCoordinateChange_back (c d : OpenPartialHomeomorph X (H n)) (w : E n)
    (hw : w ∈ halfSpaceCoordinateOverlap c d) :
    d.symm ((𝓡∂ n).symm (halfSpaceCoordinateChange c d w)) = c.symm ((𝓡∂ n).symm w) := by
  let x := c.symm ((𝓡∂ n).symm w)
  change d.symm ((𝓡∂ n).symm ((𝓡∂ n) (d x))) = x
  rw [(𝓡∂ n).left_inv]
  exact d.left_inv (show x ∈ d.source from hw.1.2)

theorem halfSpaceCoordinateOverlap_reverse (c d : OpenPartialHomeomorph X (H n)) (w : E n)
    (hw : w ∈ halfSpaceCoordinateOverlap c d) :
    halfSpaceCoordinateChange c d w ∈ halfSpaceCoordinateOverlap d c := by
  refine ⟨⟨?_, ?_⟩, halfSpaceCoordinateChange_mem_range c d w⟩
  · change (𝓡∂ n).symm ((𝓡∂ n) (d (c.symm ((𝓡∂ n).symm w)))) ∈ d.target
    rw [(𝓡∂ n).left_inv]
    exact d.map_source hw.1.2
  · change d.symm ((𝓡∂ n).symm (halfSpaceCoordinateChange c d w)) ∈ c.source
    rw [halfSpaceCoordinateChange_back c d w hw]
    exact c.map_target hw.1.1

theorem halfSpaceCoordinateOverlap_after (c d e : OpenPartialHomeomorph X (H n)) (w : E n)
    (hd : w ∈ halfSpaceCoordinateOverlap c d) (he : w ∈ halfSpaceCoordinateOverlap c e) :
    halfSpaceCoordinateChange c d w ∈ halfSpaceCoordinateOverlap d e := by
  refine ⟨⟨(halfSpaceCoordinateOverlap_reverse c d w hd).1.1, ?_⟩, halfSpaceCoordinateChange_mem_range c d w⟩
  change d.symm ((𝓡∂ n).symm (halfSpaceCoordinateChange c d w)) ∈ e.source
  rw [halfSpaceCoordinateChange_back c d w hd]
  exact he.1.2

/-- Chain rule for the actual chart changes on the closed half-space,
including at boundary points. -/
theorem halfSpaceCoordinateChange_fderivWithin_comp (c d e : OpenPartialHomeomorph X (H n))
    (hab : ContDiffOn ℝ ∞ (halfSpaceCoordinateChange c d) (halfSpaceCoordinateOverlap c d))
    (hbc : ContDiffOn ℝ ∞ (halfSpaceCoordinateChange d e) (halfSpaceCoordinateOverlap d e))
    (w : E n) (hD : w ∈ halfSpaceCoordinateOverlap c d) (hE : w ∈ halfSpaceCoordinateOverlap c e) :
    fderivWithin ℝ (halfSpaceCoordinateChange c e) (range (𝓡∂ n)) w =
      (fderivWithin ℝ (halfSpaceCoordinateChange d e) (range (𝓡∂ n)) (halfSpaceCoordinateChange c d w)).comp
        (fderivWithin ℝ (halfSpaceCoordinateChange c d) (range (𝓡∂ n)) w) := by
  let S := range (𝓡∂ n)
  let f := halfSpaceCoordinateChange c d
  let g := halfSpaceCoordinateChange d e
  let h := halfSpaceCoordinateChange c e
  have hF := halfSpaceCoordinateChange_contDiffWithinAt_range c d hab w hD
  have hG := halfSpaceCoordinateChange_contDiffWithinAt_range d e hbc (f w)
    (halfSpaceCoordinateOverlap_after c d e w hD hE)
  have hDer := ((hG.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp w
    (hF.differentiableWithinAt (by simp)).hasFDerivWithinAt (fun v _ => halfSpaceCoordinateChange_mem_range c d v))
  have hEq (v : E n) (hv : v ∈ halfSpaceCoordinateOverlap c d) :
      h v = g (f v) := by
    change (𝓡∂ n) (e (c.symm ((𝓡∂ n).symm v))) =
      (𝓡∂ n) (e (d.symm ((𝓡∂ n).symm (f v))))
    rw [halfSpaceCoordinateChange_back c d v hv]
  have hEv : ∀ᶠ v in 𝓝[S] w, v ∈ halfSpaceCoordinateOverlap c d :=
    halfSpaceCoordinateOverlap_mem_nhdsWithin c d w hD
  have hNear : h =ᶠ[𝓝[S] w] g ∘ f :=
    hEv.mono (fun v hv => hEq v hv)
  exact (hDer.congr_of_eventuallyEq hNear (hEq w hD)).fderivWithin ((𝓡∂ n).uniqueDiffOn w hD.2)

private theorem halfSpaceCoordinateChange_self_fderivWithin (c : OpenPartialHomeomorph X (H n)) (w : E n)
    (hw : w ∈ halfSpaceCoordinateOverlap c c) :
    fderivWithin ℝ (halfSpaceCoordinateChange c c) (range (𝓡∂ n)) w = ContinuousLinearMap.id ℝ (E n) := by
  have hEq (v : E n) (hv : v ∈ halfSpaceCoordinateOverlap c c) : halfSpaceCoordinateChange c c v = v := by
    change (𝓡∂ n) (c (c.symm ((𝓡∂ n).symm v))) = v
    rw [c.right_inv hv.1.1, (𝓡∂ n).right_inv hv.2]
  have hEv : ∀ᶠ v in 𝓝[range (𝓡∂ n)] w, v ∈ halfSpaceCoordinateOverlap c c :=
    halfSpaceCoordinateOverlap_mem_nhdsWithin c c w hw
  have hNear : halfSpaceCoordinateChange c c =ᶠ[𝓝[range (𝓡∂ n)] w] id :=
    hEv.mono (fun v hv => hEq v hv)
  exact ((hasFDerivWithinAt_id w (range (𝓡∂ n))).congr_of_eventuallyEq hNear (hEq w hw)).fderivWithin
    ((𝓡∂ n).uniqueDiffOn w hw.2)

/-- Smooth inverse charts have inverse model derivatives, so their
Jacobian determinants are nonzero even at the boundary. -/
theorem halfSpaceCoordinateChange_inverse_det_product (c d : OpenPartialHomeomorph X (H n))
    (hab : ContDiffOn ℝ ∞ (halfSpaceCoordinateChange c d) (halfSpaceCoordinateOverlap c d))
    (hba : ContDiffOn ℝ ∞ (halfSpaceCoordinateChange d c) (halfSpaceCoordinateOverlap d c))
    (w : E n) (hw : w ∈ halfSpaceCoordinateOverlap c d) :
    (fderivWithin ℝ (halfSpaceCoordinateChange d c) (range (𝓡∂ n)) (halfSpaceCoordinateChange c d w)).toLinearMap.det *
      (fderivWithin ℝ (halfSpaceCoordinateChange c d) (range (𝓡∂ n)) w).toLinearMap.det = 1 := by
  have hSelf : w ∈ halfSpaceCoordinateOverlap c c :=
    ⟨⟨hw.1.1, c.map_target hw.1.1⟩, hw.2⟩
  have h := halfSpaceCoordinateChange_fderivWithin_comp c d c hab hba w hw hSelf
  rw [halfSpaceCoordinateChange_self_fderivWithin c w hSelf] at h
  have hDet := congrArg (fun M : E n →L[ℝ] E n => M.toLinearMap.det) h
  change (LinearMap.id : E n →ₗ[ℝ] E n).det =
    ((fderivWithin ℝ (halfSpaceCoordinateChange d c) (range (𝓡∂ n)) (halfSpaceCoordinateChange c d w)).toLinearMap.comp
      (fderivWithin ℝ (halfSpaceCoordinateChange c d) (range (𝓡∂ n)) w).toLinearMap).det at hDet
  rw [LinearMap.det_id, LinearMap.det_comp] at hDet
  exact hDet.symm

theorem halfSpaceCoordinateChange_det_ne_zero (c d : OpenPartialHomeomorph X (H n))
    (hab : ContDiffOn ℝ ∞ (halfSpaceCoordinateChange c d) (halfSpaceCoordinateOverlap c d))
    (hba : ContDiffOn ℝ ∞ (halfSpaceCoordinateChange d c) (halfSpaceCoordinateOverlap d c))
    (w : E n) (hw : w ∈ halfSpaceCoordinateOverlap c d) :
    (fderivWithin ℝ (halfSpaceCoordinateChange c d) (range (𝓡∂ n)) w).toLinearMap.det ≠ 0 := by
  intro hZero
  have h := halfSpaceCoordinateChange_inverse_det_product c d hab hba w hw
  rw [hZero, mul_zero] at h
  exact zero_ne_one h

theorem halfSpaceCoordinateChange_det_pos_of_inverse_pos (c d : OpenPartialHomeomorph X (H n))
    (hab : ContDiffOn ℝ ∞ (halfSpaceCoordinateChange c d) (halfSpaceCoordinateOverlap c d))
    (hba : ContDiffOn ℝ ∞ (halfSpaceCoordinateChange d c) (halfSpaceCoordinateOverlap d c))
    (w : E n) (hw : w ∈ halfSpaceCoordinateOverlap c d)
    (hPos : 0 < (fderivWithin ℝ (halfSpaceCoordinateChange d c) (range (𝓡∂ n)) (halfSpaceCoordinateChange c d w)).toLinearMap.det) :
    0 < (fderivWithin ℝ (halfSpaceCoordinateChange c d) (range (𝓡∂ n)) w).toLinearMap.det :=
  pos_of_mul_pos_right ((halfSpaceCoordinateChange_inverse_det_product c d hab hba w hw).symm ▸ zero_lt_one) hPos.le

/-- Positivity on the positive-coordinate interior of a smooth
invertible transition extends to its zero-coordinate boundary by
continuity of the derivative and its nonvanishing at the boundary. -/
theorem halfSpaceCoordinateChange_det_pos_of_interior (c d : OpenPartialHomeomorph X (H n))
    (hab : ContDiffOn ℝ ∞ (halfSpaceCoordinateChange c d) (halfSpaceCoordinateOverlap c d))
    (hba : ContDiffOn ℝ ∞ (halfSpaceCoordinateChange d c) (halfSpaceCoordinateOverlap d c))
    (hInterior : ∀ v : E n, v ∈ halfSpaceCoordinateOverlap c d → 0 < v 0 →
      0 < (fderivWithin ℝ (halfSpaceCoordinateChange c d) (range (𝓡∂ n)) v).toLinearMap.det)
    (w : E n) (hw : w ∈ halfSpaceCoordinateOverlap c d) :
    0 < (fderivWithin ℝ (halfSpaceCoordinateChange c d) (range (𝓡∂ n)) w).toLinearMap.det := by
  let S := range (𝓡∂ n)
  let f := halfSpaceCoordinateChange c d
  let g (v : E n) := (fderivWithin ℝ f S v).toLinearMap.det
  have hw0 : 0 ≤ w 0 := by
    have h := hw.2
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  have hSmooth := halfSpaceCoordinateChange_contDiffWithinAt_range c d hab w hw
  have hDer : ContinuousWithinAt (fderivWithin ℝ f S) S w :=
    (hSmooth.fderivWithin_right (m := 0) (𝓡∂ n).uniqueDiffOn (by simp) hw.2).continuousWithinAt
  have hCont : ContinuousWithinAt g S w :=
    ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt hDer
  have hNZ := halfSpaceCoordinateChange_det_ne_zero c d hab hba w hw
  change 0 < g w
  by_contra h
  have hNeg : g w < 0 := lt_of_le_of_ne (le_of_not_gt h) hNZ
  have hNear : ∀ᶠ v in 𝓝[S] w, g v < 0 :=
    hCont.eventually (isOpen_Iio.eventually_mem hNeg)
  let direction : E n := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let ray (t : ℝ) : E n := w + t • direction
  have hRay : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  have hRay0 : ray 0 = w := by simp [ray]
  have hFirst (t : ℝ) : ray t 0 = w 0 + t := by
    change (w + t • direction).ofLp 0 = w.ofLp 0 + t
    rw [PiLp.add_apply, PiLp.smul_apply]
    change w.ofLp 0 + t * 1 = _
    ring
  have hRayRange : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] (0 : ℝ), ray t ∈ S := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    change ray t ∈ range (𝓡∂ n)
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ ray t 0
    rw [hFirst]
    exact add_nonneg hw0 ht.le
  have hRayT : Tendsto ray (𝓝[Ioi (0 : ℝ)] (0 : ℝ)) (𝓝[S] w) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hRayRange⟩
    rw [← hRay0]
    exact hRay.continuousAt.continuousWithinAt
  have hClosure : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact (show (0 : ℝ) ≤ 0 from le_rfl)
  haveI : (𝓝[Ioi (0 : ℝ)] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hClosure
  have hFalse : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] (0 : ℝ), False := by
    filter_upwards [hRayT.eventually hNear, hRayT.eventually (halfSpaceCoordinateOverlap_mem_nhdsWithin c d w hw),
      self_mem_nhdsWithin] with t htNeg htOverlap ht
    change 0 < t at ht
    have hPos : 0 < ray t 0 := by rw [hFirst]; exact add_pos_of_nonneg_of_pos hw0 ht
    exact (not_lt_of_ge (hInterior (ray t) htOverlap hPos).le) htNeg
  obtain ⟨_, hf⟩ := hFalse.exists
  exact hf


end

end Uniruledness.AbelianCover
