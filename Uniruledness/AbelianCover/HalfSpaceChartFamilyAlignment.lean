import Uniruledness.AbelianCover.HalfSpaceChartOrientationSign
import Uniruledness.AbelianCover.HalfSpaceOrientationReflection

/-!
# Aligning two smooth oriented chart families on a connected overlap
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

private abbrev Chart := OpenPartialHomeomorph X (H n)
private abbrev Reflection (n : ℕ) [NeZero n] := H n ≃ₘ^∞⟮I n,I n⟯ H n

/-- Postcompose a chart with a fixed smooth model transformation. -/
def halfSpaceChartPostcompose (c : Chart (X := X) (n := n)) (R : Reflection n) :
    Chart (X := X) (n := n) :=
  c.trans R.toHomeomorph.toOpenPartialHomeomorph

omit [ChartedSpace (H n) X] [IsManifold (I n) ∞ X] in
@[simp] theorem halfSpaceChartPostcompose_source (c : Chart (X := X) (n := n)) (R : Reflection n) :
    (halfSpaceChartPostcompose c R).source = c.source := by
  ext x
  change (x ∈ c.source ∧ c x ∈ univ) ↔ x ∈ c.source
  simp

@[simp] theorem halfSpaceChartPostcompose_apply (c : Chart (X := X) (n := n)) (R : Reflection n) (x : X) :
    halfSpaceChartPostcompose c R x = R (c x) := rfl

theorem halfSpaceChartPostcompose_mem_maximalAtlas (c : Chart (X := X) (n := n)) (R : Reflection n)
    (hc : c ∈ IsManifold.maximalAtlas (I n) ∞ X) :
    halfSpaceChartPostcompose c R ∈ IsManifold.maximalAtlas (I n) ∞ X := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · rw [halfSpaceChartPostcompose_source]
    exact R.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hc)
  · change ContMDiffOn (I n) (I n) ∞ (fun x => c.symm (R.symm x))
      (halfSpaceChartPostcompose c R).target
    exact (contMDiffOn_symm_of_mem_maximalAtlas hc).comp R.symm.contMDiff.contMDiffOn
      (fun x hx => hx.2)

/-- The chart change to its linear postcomposition has the fixed
ordinary determinant of that model transformation. -/
theorem halfSpaceChartJacobian_postcompose_self (c : Chart (X := X) (n := n)) (R : Reflection n)
    (L : E n ≃L[ℝ] E n) (hR : ∀ y : H n, (R y).val = L y.val)
    (x : X) (hx : x ∈ c.source) :
    halfSpaceChartJacobian c (halfSpaceChartPostcompose c R) x = L.toLinearMap.det := by
  let d := halfSpaceChartPostcompose c R
  let w := I n (c x)
  have hw := halfSpaceChartCoordinateOverlap_point c d x ⟨hx,by simpa [d] using hx⟩
  have hEq : halfSpaceCoordinateChange c d =ᶠ[𝓝[range (I n)] w] (L : E n → E n) := by
    filter_upwards [halfSpaceCoordinateOverlap_mem_nhdsWithin c d w hw] with y hy
    change (I n) (R (c (c.symm ((I n).symm y)))) = L y
    rw [c.right_inv hy.1.1]
    change (R ((I n).symm y)).val = _
    rw [hR,show ((I n).symm y).val = y from (I n).right_inv hy.2]
  change (fderivWithin ℝ (halfSpaceCoordinateChange c d) (range (I n)) w).toLinearMap.det = _
  rw [hEq.fderivWithin_eq (hEq.self_of_nhdsWithin hw.2)]
  have hDer : HasFDerivWithinAt (L : E n → E n) (L : E n →L[ℝ] E n) (range (I n)) w :=
    L.hasFDerivAt.hasFDerivWithinAt
  rw [hDer.fderivWithin ((I n).uniqueDiffOn w hw.2)]
  rfl

/-- The reverse Jacobian has the same positive sign as the forward
Jacobian of compatible smooth charts. -/
theorem halfSpaceChartJacobian_reverse_pos (c d : Chart (X := X) (n := n))
    (hc : c ∈ IsManifold.maximalAtlas (I n) ∞ X) (hd : d ∈ IsManifold.maximalAtlas (I n) ∞ X)
    (x : X) (hx : x ∈ c.source ∩ d.source) (h : 0 < halfSpaceChartJacobian c d x) :
    0 < halfSpaceChartJacobian d c x := by
  have hw := halfSpaceChartCoordinateOverlap_point d c x ⟨hx.2,hx.1⟩
  have hEq : halfSpaceCoordinateChange d c (I n (d x)) = I n (c x) := by
    change (I n) (c (d.symm ((I n).symm (I n (d x))))) = _
    rw [(I n).left_inv,d.left_inv hx.2]
  apply halfSpaceCoordinateChange_det_pos_of_inverse_pos d c
    (halfSpaceCoordinateChange_contDiffOn_of_maximalAtlas d c hd hc)
    (halfSpaceCoordinateChange_contDiffOn_of_maximalAtlas c d hc hd) _ hw
  rwa [hEq]

variable (A B : Set (Chart (X := X) (n := n)))

set_option maxHeartbeats 7000000 in
/-- Two internally positive chart families covering a connected common
region can be aligned by either the identity or a single fixed
orientation reflection of the second family's model. -/
theorem halfSpaceChartFamily_exists_alignment (hn : 1 < n)
    (hA : A ⊆ IsManifold.maximalAtlas (I n) ∞ X)
    (hB : B ⊆ IsManifold.maximalAtlas (I n) ∞ X)
    (hAA : ∀ c ∈ A, ∀ d ∈ A, ∀ x ∈ c.source ∩ d.source, 0 < halfSpaceChartJacobian c d x)
    (hBB : ∀ c ∈ B, ∀ d ∈ B, ∀ x ∈ c.source ∩ d.source, 0 < halfSpaceChartJacobian c d x)
    (hConn : IsPreconnected (halfSpaceChartFamilyOverlap A B)) :
    ∃ R : Reflection n,
      (∀ y : H n, (R y).val 0 = y.val 0) ∧
      (∀ c ∈ A, ∀ d ∈ B, ∀ x ∈ c.source ∩ d.source,
        0 < halfSpaceChartJacobian c (halfSpaceChartPostcompose d R) x) ∧
      (∀ c ∈ B, ∀ d ∈ B, ∀ x ∈ c.source ∩ d.source,
        0 < halfSpaceChartJacobian (halfSpaceChartPostcompose c R) (halfSpaceChartPostcompose d R) x) := by
  obtain h | h := halfSpaceChartFamily_cross_uniform_sign A B hA hB hAA hBB hConn
  · let R := Diffeomorph.refl (I n) (H n) ∞
    have hR (c : Chart (X := X) (n := n)) : halfSpaceChartPostcompose c R = c := by
      apply OpenPartialHomeomorph.ext
      · intro x; rfl
      · intro x; rfl
      · exact halfSpaceChartPostcompose_source c R
    refine ⟨R,fun _ => rfl,?_,?_⟩
    · intro c hc d hd x hx
      rw [hR]
      exact h c hc d hd x hx
    · intro c hc d hd x hx
      rw [hR,hR]
      exact hBB c hc d hd x hx
  · obtain ⟨R,L,hDet,hR,hFix⟩ := exists_halfSpace_orientation_reflection hn
    let r := fun c : Chart (X := X) (n := n) => halfSpaceChartPostcompose c R
    have hMax (c : Chart (X := X) (n := n)) (hc : c ∈ B) : r c ∈ IsManifold.maximalAtlas (I n) ∞ X :=
      halfSpaceChartPostcompose_mem_maximalAtlas c R (hB hc)
    have hSrc (c : Chart (X := X) (n := n)) (x : X) (hx : x ∈ c.source) : x ∈ (r c).source := by
      simpa [r] using hx
    have hSelf (c : Chart (X := X) (n := n)) (x : X) (hx : x ∈ c.source) :
        halfSpaceChartJacobian c (r c) x = -1 := by
      rw [halfSpaceChartJacobian_postcompose_self c R L hR x hx,hDet]
    refine ⟨R,fun y => by rw [hR,hFix],?_,?_⟩
    · intro c hc d hd x hx
      change 0 < halfSpaceChartJacobian c (r d) x
      rw [halfSpaceChartJacobian_comp c d (r d) (hA hc) (hB hd) (hMax d hd) x hx.1 hx.2 (hSrc d x hx.2),
        hSelf d x hx.2]
      exact mul_pos_of_neg_of_neg (by norm_num) (h c hc d hd x hx)
    · intro c hc d hd x hx
      change 0 < halfSpaceChartJacobian (r c) (r d) x
      have h₁ := halfSpaceChartJacobian_comp c (r c) (r d) (hB hc) (hMax c hc) (hMax d hd)
        x hx.1 (hSrc c x hx.1) (hSrc d x hx.2)
      have h₂ := halfSpaceChartJacobian_comp c d (r d) (hB hc) (hB hd) (hMax d hd)
        x hx.1 hx.2 (hSrc d x hx.2)
      rw [hSelf c x hx.1] at h₁
      rw [hSelf d x hx.2] at h₂
      have hPos := hBB c hc d hd x hx
      linarith

end

end Uniruledness.AbelianCover
