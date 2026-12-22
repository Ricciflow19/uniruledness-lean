import Uniruledness.AbelianCover.HalfSpaceBoundaryCoordinateExtensions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Compactly supported inward chart motions for a boundary collar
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

/-- A compactly supported ordinary bump in a half-space chart,
with its entire nonnegative closed support inside the chart. -/
structure HalfSpaceLocalBoundaryPushData (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (H d) M] where
  chart : OpenPartialHomeomorph M (H d)
  mem_atlas : chart ∈ atlas (H d) M
  center : E d
  bump : ContDiffBump center
  support_subset_target : Metric.closedBall center bump.rOut ∩ range (I d) ⊆ (chart.extend (I d)).target

namespace HalfSpaceLocalBoundaryPushData

variable (C : HalfSpaceLocalBoundaryPushData d M)

private def axis : E d := realHalfSpaceConsLinearEquiv d (1, 0)

@[simp] theorem axis_first : axis (d := d) 0 = 1 := rfl

/-- The size of the chart motion, extended by zero outside the
compactly supported chart. -/
def weight (x : M) : ℝ := by
  classical
  exact if hx : x ∈ C.chart.source then C.bump (I d (C.chart x)) else 0

theorem weight_nonneg (x : M) : 0 ≤ C.weight x := by
  classical
  by_cases hx : x ∈ C.chart.source
  · rw [weight, dite_eq_left hx]
    exact C.bump.nonneg
  · simp [weight, hx]

theorem weight_of_mem_source (x : M) (hx : x ∈ C.chart.source) :
    C.weight x = C.bump (I d (C.chart x)) := by simp [weight, hx]

/-- The actual inward motion in the ordinary chart model. -/
def modelMove (t : ℝ) (w : E d) : E d :=
  w + (t * C.bump w) • axis

@[simp] theorem modelMove_zero (w : E d) : C.modelMove 0 w = w := by simp [modelMove]

theorem modelMove_contDiff : ContDiff ℝ ∞ (fun p : ℝ × E d => C.modelMove p.1 p.2) :=
  contDiff_snd.add ((contDiff_fst.mul (C.bump.contDiff.comp contDiff_snd)).smul contDiff_const)

theorem modelMove_maps_halfSpace (t : ℝ) (w : E d) (ht : 0 ≤ t) (hw : w ∈ range (I d)) :
    C.modelMove t w ∈ range (I d) := by
  rw [range_modelWithCornersEuclideanHalfSpace] at hw ⊢
  change 0 ≤ (w + (t * C.bump w) • axis).ofLp 0
  rw [PiLp.add_apply, PiLp.smul_apply]
  change 0 ≤ w 0 + (t * C.bump w) * 1
  rw [mul_one]
  exact add_nonneg hw (mul_nonneg ht C.bump.nonneg)

/-- Apply the supported local motion, using the identity outside its
chart and whenever the displaced coordinate is outside its actual
target. For small nonnegative time near any fixed point the latter
fallback never occurs where the bump is active. -/
def move (t : ℝ) (x : M) : M := by
  classical
  let e := C.chart.extend (I d)
  exact if hx : x ∈ C.chart.source then
    let w := e x
    if h : C.modelMove t w ∈ e.target then e.symm (C.modelMove t w) else x
  else x

@[simp] theorem move_zero (x : M) : C.move 0 x = x := by
  classical
  by_cases hx : x ∈ C.chart.source
  · have he : C.chart.extend (I d) x ∈ (C.chart.extend (I d)).target :=
      (C.chart.extend (I d)).map_source ((OpenPartialHomeomorph.extend_source C.chart (I := I d)).symm ▸ hx)
    simp only [move, dite_eq_left hx, modelMove_zero, dite_eq_left he]
    exact (C.chart.extend (I d)).left_inv ((OpenPartialHomeomorph.extend_source C.chart (I := I d)).symm ▸ hx)
  · simp [move, hx]

theorem move_apply (t : ℝ) (x : M) (hx : x ∈ C.chart.source)
    (h : C.modelMove t (C.chart.extend (I d) x) ∈ (C.chart.extend (I d)).target) :
    C.move t x = (C.chart.extend (I d)).symm (C.modelMove t (C.chart.extend (I d) x)) := by
  classical
  simp only [move, dite_eq_left hx, dite_eq_left h]

/-- The retained support is a genuine compact subset of the chart
source in the original manifold topology. -/
def supportCore : Set M :=
  (C.chart.extend (I d)).symm '' (Metric.closedBall C.center C.bump.rOut ∩ range (I d))

theorem supportCore_subset_source : C.supportCore ⊆ C.chart.source := by
  rintro _ ⟨v, hv, rfl⟩
  exact (OpenPartialHomeomorph.extend_source C.chart (I := I d)) ▸
    ((C.chart.extend (I d)).map_target (C.support_subset_target hv))

theorem supportCore_isCompact : IsCompact C.supportCore :=
  ((isCompact_closedBall C.center C.bump.rOut).inter_right (I d).isClosed_range).image_of_continuousOn
    ((C.chart.continuousOn_extend_symm (I := I d)).mono C.support_subset_target)

theorem move_eq_self_of_not_mem_supportCore (t : ℝ) (x : M) (hx : x ∉ C.supportCore) :
    C.move t x = x := by
  classical
  by_cases hx' : x ∈ C.chart.source
  · let e := C.chart.extend (I d)
    have hSrc : x ∈ e.source := (OpenPartialHomeomorph.extend_source C.chart (I := I d)).symm ▸ hx'
    have hZero : C.bump (e x) = 0 := by
      by_contra h
      have hb : e x ∈ support (C.bump : E d → ℝ) := h
      rw [C.bump.support_eq] at hb
      have hIn : e x ∈ Metric.closedBall C.center C.bump.rOut ∩ range (I d) :=
        ⟨Metric.ball_subset_closedBall hb, mem_range_self (C.chart x)⟩
      exact hx ⟨e x, hIn, e.left_inv hSrc⟩
    have heq : C.modelMove t (e x) = e x := by simp [modelMove, hZero]
    have he : C.modelMove t (e x) ∈ e.target := heq.symm ▸ e.map_source hSrc
    rw [C.move_apply t x hx' he, heq, e.left_inv hSrc]
  · simp [move, hx']

/-- The positive-weight patch is open in the original manifold. -/
theorem weight_positive_isOpen : IsOpen {x | 0 < C.weight x} := by
  let e := C.chart.extend (I d)
  have hEq : {x | 0 < C.weight x} =
      C.chart.source ∩ (fun x => C.bump (e x)) ⁻¹' Ioi (0 : ℝ) := by
    ext x
    classical
    by_cases hx : x ∈ C.chart.source
    · simp [weight, hx, e, OpenPartialHomeomorph.extend_coe]
    · simp [weight, hx]
  rw [hEq]
  have hC : ContinuousOn (fun x => C.bump (e x)) C.chart.source :=
    (C.bump.contDiff (n := 1)).continuous.comp_continuousOn
      (OpenPartialHomeomorph.extend_source C.chart (I := I d) ▸ C.chart.continuousOn_extend (I := I d))
  exact hC.isOpen_inter_preimage C.chart.open_source isOpen_Ioi

end HalfSpaceLocalBoundaryPushData

/-- Every boundary point has a compactly supported inward chart
motion with positive weight at that point. -/
theorem exists_halfSpaceLocalBoundaryPushData (x : (I d).boundary M) :
    ∃ C : HalfSpaceLocalBoundaryPushData d M, 0 < C.weight x.val := by
  let c := chartAt (H d) x.val
  let e := c.extend (I d)
  let w := e x.val
  have hx : x.val ∈ c.source := mem_chart_source _ _
  have hO : IsOpen ((I d).symm ⁻¹' c.target) :=
    c.open_target.preimage (I d).continuous_symm
  have hwO : w ∈ (I d).symm ⁻¹' c.target := by
    change (I d).symm ((I d) (c x.val)) ∈ c.target
    rw [(I d).left_inv]
    exact c.map_source hx
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hwO)
  let b : ContDiffBump w := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let C : HalfSpaceLocalBoundaryPushData d M :=
    ⟨c, chart_mem_atlas _ _, w, b, by
      intro v hv
      rw [c.extend_target]
      refine ⟨hBall ?_, hv.2⟩
      have hR : dist v w ≤ r / 2 := hv.1
      exact Metric.mem_ball.mpr (by linarith)⟩
  refine ⟨C, ?_⟩
  rw [C.weight_of_mem_source x.val hx]
  have hBump : b w ≠ 0 := by
    have h : w ∈ support (b : E d → ℝ) := by
      rw [b.support_eq]
      exact Metric.mem_ball_self (by change 0 < r / 2; linarith)
    exact h
  exact lt_of_le_of_ne b.nonneg (Ne.symm hBump)

end

end Uniruledness.AbelianCover
