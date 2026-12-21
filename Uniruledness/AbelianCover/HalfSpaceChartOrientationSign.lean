import Uniruledness.AbelianCover.HalfSpaceCoordinateJacobianComposition

/-!
# The uniform sign between two oriented families of half-space charts
-/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev H (n : ℕ) [NeZero n] := EuclideanHalfSpace n
private abbrev I (n : ℕ) [NeZero n] := 𝓡∂ n

variable {X : Type*} [TopologicalSpace X] {n : ℕ} [NeZero n]
  [ChartedSpace (H n) X] [IsManifold (I n) ∞ X]

/-- The chart transition Jacobian at the represented manifold point. -/
def halfSpaceChartJacobian (c d : OpenPartialHomeomorph X (H n)) (x : X) : ℝ :=
  (fderivWithin ℝ (halfSpaceCoordinateChange c d) (range (I n)) (I n (c x))).toLinearMap.det

theorem halfSpaceChartCoordinateOverlap_point (c d : OpenPartialHomeomorph X (H n)) (x : X)
    (hx : x ∈ c.source ∩ d.source) : I n (c x) ∈ halfSpaceCoordinateOverlap c d := by
  refine ⟨⟨?_,?_⟩,mem_range_self _⟩
  · rw [(I n).left_inv]
    exact c.map_source hx.1
  · change c.symm ((I n).symm (I n (c x))) ∈ d.source
    rw [(I n).left_inv,c.left_inv hx.1]
    exact hx.2

theorem halfSpaceCoordinateChange_contDiffOn_of_maximalAtlas (c d : OpenPartialHomeomorph X (H n))
    (hc : c ∈ IsManifold.maximalAtlas (I n) ∞ X)
    (hd : d ∈ IsManifold.maximalAtlas (I n) ∞ X) :
    ContDiffOn ℝ ∞ (halfSpaceCoordinateChange c d) (halfSpaceCoordinateOverlap c d) :=
  (IsManifold.compatible_of_mem_maximalAtlas hc hd).1

/-- Compatible smooth charts have nonzero transition determinant
at every represented overlap point. -/
theorem halfSpaceChartJacobian_ne_zero (c d : OpenPartialHomeomorph X (H n))
    (hc : c ∈ IsManifold.maximalAtlas (I n) ∞ X) (hd : d ∈ IsManifold.maximalAtlas (I n) ∞ X)
    (x : X) (hx : x ∈ c.source ∩ d.source) :
    halfSpaceChartJacobian c d x ≠ 0 :=
  halfSpaceCoordinateChange_det_ne_zero c d
    (halfSpaceCoordinateChange_contDiffOn_of_maximalAtlas c d hc hd)
    (halfSpaceCoordinateChange_contDiffOn_of_maximalAtlas d c hd hc) _
    (halfSpaceChartCoordinateOverlap_point c d x hx)

/-- The determinant of a change between smooth compatible charts is
continuous, including at the genuine half-space boundary. -/
theorem halfSpaceChartJacobian_continuousOn (c d : OpenPartialHomeomorph X (H n))
    (hc : c ∈ IsManifold.maximalAtlas (I n) ∞ X) (hd : d ∈ IsManifold.maximalAtlas (I n) ∞ X) :
    ContinuousOn (halfSpaceChartJacobian c d) (c.source ∩ d.source) := by
  intro x hx
  let w := I n (c x)
  let S := range (I n)
  let f := halfSpaceCoordinateChange c d
  let g (u : E n) := (fderivWithin ℝ f S u).toLinearMap.det
  have hw := halfSpaceChartCoordinateOverlap_point c d x hx
  have hSmooth := halfSpaceCoordinateChange_contDiffWithinAt_range c d
    (halfSpaceCoordinateChange_contDiffOn_of_maximalAtlas c d hc hd) w hw
  have hDer : ContinuousWithinAt (fderivWithin ℝ f S) S w :=
    (hSmooth.fderivWithin_right (m := 0) (I n).uniqueDiffOn (by simp) hw.2).continuousWithinAt
  have hCont : ContinuousWithinAt g S w :=
    ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt hDer
  have hCoord : ContinuousWithinAt (fun x => I n (c x)) (c.source ∩ d.source) x :=
    (I n).continuous.continuousAt.comp_continuousWithinAt
      ((c.continuousOn x hx.1).mono inter_subset_left)
  change ContinuousWithinAt (g ∘ (fun x => I n (c x))) (c.source ∩ d.source) x
  exact hCont.comp hCoord (fun _ _ => mem_range_self _)

/-- At a fixed point the chart Jacobians satisfy the multiplicative chain rule. -/
theorem halfSpaceChartJacobian_comp (c d e : OpenPartialHomeomorph X (H n))
    (hc : c ∈ IsManifold.maximalAtlas (I n) ∞ X)
    (hd : d ∈ IsManifold.maximalAtlas (I n) ∞ X)
    (he : e ∈ IsManifold.maximalAtlas (I n) ∞ X) (x : X)
    (hxc : x ∈ c.source) (hxd : x ∈ d.source) (hxe : x ∈ e.source) :
    halfSpaceChartJacobian c e x =
      halfSpaceChartJacobian d e x * halfSpaceChartJacobian c d x := by
  have h := halfSpaceCoordinateChange_fderivWithin_comp c d e
    (halfSpaceCoordinateChange_contDiffOn_of_maximalAtlas c d hc hd)
    (halfSpaceCoordinateChange_contDiffOn_of_maximalAtlas d e hd he) _
    (halfSpaceChartCoordinateOverlap_point c d x ⟨hxc,hxd⟩)
    (halfSpaceChartCoordinateOverlap_point c e x ⟨hxc,hxe⟩)
  have hEq : halfSpaceCoordinateChange c d (I n (c x)) = I n (d x) := by
    change I n (d (c.symm ((I n).symm (I n (c x))))) = _
    rw [(I n).left_inv,c.left_inv hxc]
  rw [hEq] at h
  unfold halfSpaceChartJacobian
  rw [h]
  exact LinearMap.det_comp _ _

/-- Smooth compatible charts of a positively oriented atlas have
positive Jacobians at points of their overlap. -/
theorem halfSpaceChartJacobian_pos_of_atlas (h : PositiveJacobianAtlas (I n) X)
    (c d : OpenPartialHomeomorph X (H n)) (hc : c ∈ atlas (H n) X) (hd : d ∈ atlas (H n) X)
    (x : X) (hx : x ∈ c.source ∩ d.source) :
    0 < halfSpaceChartJacobian c d x :=
  h c hc d hd _ (halfSpaceChartCoordinateOverlap_point c d x hx)

private abbrev Chart := OpenPartialHomeomorph X (H n)

/-- The domain covered by both of two specified chart families. -/
def halfSpaceChartFamilyOverlap (A B : Set (Chart (X := X) (n := n))) : Set X :=
  {x | ∃ c ∈ A, ∃ d ∈ B, x ∈ c.source ∩ d.source}

private def crossPositive (A B : Set (Chart (X := X) (n := n))) : Set X :=
  {x | ∃ c ∈ A, ∃ d ∈ B, x ∈ c.source ∩ d.source ∧ 0 < halfSpaceChartJacobian c d x}

private def crossNegative (A B : Set (Chart (X := X) (n := n))) : Set X :=
  {x | ∃ c ∈ A, ∃ d ∈ B, x ∈ c.source ∩ d.source ∧ halfSpaceChartJacobian c d x < 0}

variable (A B : Set (Chart (X := X) (n := n)))

private theorem crossPositive_open
    (hA : A ⊆ IsManifold.maximalAtlas (I n) ∞ X)
    (hB : B ⊆ IsManifold.maximalAtlas (I n) ∞ X) : IsOpen (crossPositive A B) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨c,hc,d,hd,hx,hpos⟩
  have hCont := halfSpaceChartJacobian_continuousOn c d (hA hc) (hB hd)
  have hNear : {y | y ∈ c.source ∩ d.source ∧ 0 < halfSpaceChartJacobian c d y} ∈ 𝓝 x := by
    have hO := c.open_source.inter d.open_source
    have hAt : ContinuousAt (halfSpaceChartJacobian c d) x := (hCont x hx).continuousAt (hO.mem_nhds hx)
    filter_upwards [hO.eventually_mem hx,hAt.eventually (isOpen_Ioi.eventually_mem (show halfSpaceChartJacobian c d x ∈ Ioi (0 : ℝ) from hpos))] with y hy hs
    exact ⟨hy,hs⟩
  exact mem_of_superset hNear (fun y hy => ⟨c,hc,d,hd,hy⟩)

private theorem crossNegative_open
    (hA : A ⊆ IsManifold.maximalAtlas (I n) ∞ X)
    (hB : B ⊆ IsManifold.maximalAtlas (I n) ∞ X) : IsOpen (crossNegative A B) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨c,hc,d,hd,hx,hneg⟩
  have hCont := halfSpaceChartJacobian_continuousOn c d (hA hc) (hB hd)
  have hNear : {y | y ∈ c.source ∩ d.source ∧ halfSpaceChartJacobian c d y < 0} ∈ 𝓝 x := by
    have hO := c.open_source.inter d.open_source
    have hAt : ContinuousAt (halfSpaceChartJacobian c d) x := (hCont x hx).continuousAt (hO.mem_nhds hx)
    filter_upwards [hO.eventually_mem hx,hAt.eventually (isOpen_Iio.eventually_mem (show halfSpaceChartJacobian c d x ∈ Iio (0 : ℝ) from hneg))] with y hy hs
    exact ⟨hy,hs⟩
  exact mem_of_superset hNear (fun y hy => ⟨c,hc,d,hd,hy⟩)

/-- On a connected common region, all mixed Jacobians have one sign
if each of the two smooth chart families is internally positive. -/
theorem halfSpaceChartFamily_cross_uniform_sign
    (hA : A ⊆ IsManifold.maximalAtlas (I n) ∞ X)
    (hB : B ⊆ IsManifold.maximalAtlas (I n) ∞ X)
    (hAA : ∀ c ∈ A, ∀ d ∈ A, ∀ x ∈ c.source ∩ d.source, 0 < halfSpaceChartJacobian c d x)
    (hBB : ∀ c ∈ B, ∀ d ∈ B, ∀ x ∈ c.source ∩ d.source, 0 < halfSpaceChartJacobian c d x)
    (hConn : IsPreconnected (halfSpaceChartFamilyOverlap A B)) :
    (∀ c ∈ A, ∀ d ∈ B, ∀ x ∈ c.source ∩ d.source, 0 < halfSpaceChartJacobian c d x) ∨
    (∀ c ∈ A, ∀ d ∈ B, ∀ x ∈ c.source ∩ d.source, halfSpaceChartJacobian c d x < 0) := by
  have hChain (c c' d d' : Chart (X := X) (n := n)) (hc : c ∈ A) (hc' : c' ∈ A)
      (hd : d ∈ B) (hd' : d' ∈ B) (x : X) (hx : x ∈ c.source ∩ d.source)
      (hx' : x ∈ c'.source ∩ d'.source) :
      halfSpaceChartJacobian c' d' x =
        halfSpaceChartJacobian d d' x * (halfSpaceChartJacobian c d x * halfSpaceChartJacobian c' c x) := by
    rw [halfSpaceChartJacobian_comp c' d d' (hA hc') (hB hd) (hB hd') x hx'.1 hx.2 hx'.2,
      halfSpaceChartJacobian_comp c' c d (hA hc') (hA hc) (hB hd) x hx'.1 hx.1 hx.2]
  have hDisj : Disjoint (crossPositive A B) (crossNegative A B) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨c,hc,d,hd,hx,hpos⟩ ⟨c',hc',d',hd',hx',hneg⟩
    rw [hChain c c' d d' hc hc' hd hd' x hx hx'] at hneg
    exact (not_lt_of_ge (mul_pos (hBB d hd d' hd' x ⟨hx.2,hx'.2⟩)
      (mul_pos hpos (hAA c' hc' c hc x ⟨hx'.1,hx.1⟩))).le) hneg
  have hCover : halfSpaceChartFamilyOverlap A B ⊆ crossPositive A B ∪ crossNegative A B := by
    rintro x ⟨c,hc,d,hd,hx⟩
    rcases lt_or_gt_of_ne (halfSpaceChartJacobian_ne_zero c d (hA hc) (hB hd) x hx) with h | h
    · exact Or.inr ⟨c,hc,d,hd,hx,h⟩
    · exact Or.inl ⟨c,hc,d,hd,hx,h⟩
  rcases hConn.subset_or_subset (crossPositive_open A B hA hB) (crossNegative_open A B hA hB) hDisj hCover with h | h
  · left
    intro c hc d hd x hx
    have hp : x ∈ crossPositive A B := h ⟨c,hc,d,hd,hx⟩
    by_contra hn
    have hneg := lt_of_le_of_ne (le_of_not_gt hn) (halfSpaceChartJacobian_ne_zero c d (hA hc) (hB hd) x hx)
    exact Set.disjoint_left.mp hDisj hp ⟨c,hc,d,hd,hx,hneg⟩
  · right
    intro c hc d hd x hx
    have hp : x ∈ crossNegative A B := h ⟨c,hc,d,hd,hx⟩
    by_contra hn
    have hpos := lt_of_le_of_ne (le_of_not_gt hn) (halfSpaceChartJacobian_ne_zero c d (hA hc) (hB hd) x hx).symm
    exact Set.disjoint_left.mp hDisj ⟨c,hc,d,hd,hx,hpos⟩ hp

end

end Uniruledness.AbelianCover
