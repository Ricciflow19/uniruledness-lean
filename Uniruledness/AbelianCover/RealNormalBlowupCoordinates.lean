import Uniruledness.AbelianCover.RealProjectiveThreeOrientation
import Uniruledness.AbelianCover.CompactSmoothRadialDivision

/-!
# Local smooth real blow-up coordinates for a codimension-four reflection

A nonzero homogeneous pivot selects one representative of the sign
orbit. At radius zero the divided normal coordinate is the derivative
in the normal direction; smooth radial division makes the change of
coordinates extend to the exceptional projective fiber.
-/

namespace Uniruledness.AbelianCover

open Filter Set Function Topology
open scoped ContDiff Topology

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev Ambient := U × V
private abbrev Blow := ℝ × (U × U)

/-- Blow-up coordinates away from zero, using a unit projective pivot
and a signed ordinary radial coordinate. -/
def realNormalBlowupAmbientPoint (i : Fin 4) (p : Blow) : Ambient :=
  (p.2.1, p.1 • realProjectiveThreeLift i p.2.2)

theorem realNormalBlowupAmbientPoint_contDiff (i : Fin 4) :
    ContDiff ℝ ∞ (realNormalBlowupAmbientPoint i) :=
  (contDiff_fst.comp contDiff_snd).prodMk
    (contDiff_fst.smul ((realProjectiveThreeLift_contDiff i).comp (contDiff_snd.comp contDiff_snd)))

/-- The canonical smooth divided normal coordinate in a transition. -/
def realNormalBlowupDividedNormal (G : Ambient → Ambient) (i : Fin 4) (p : Blow) : V :=
  radialDivision (fun w : Blow => (G (realNormalBlowupAmbientPoint i w)).2) p

theorem realNormalBlowupDividedNormal_nonzero_radius (G : Ambient → Ambient) (i : Fin 4)
    (p : Blow) (hp : p.1 ≠ 0) :
    p.1 • realNormalBlowupDividedNormal G i p = (G (realNormalBlowupAmbientPoint i p)).2 := by
  rw [realNormalBlowupDividedNormal, radialDivision, if_neg hp, smul_smul, mul_inv_cancel₀ hp, one_smul]

/-- The divided field is smooth near a point of the real zero section,
provided the ordinary transition is smooth and preserves the zero section. -/
theorem realNormalBlowupDividedNormal_eventually_smooth_zero (G : Ambient → Ambient) (i : Fin 4)
    (x z : U)
    (hG : ∀ᶠ w in 𝓝 ((x, 0) : Ambient), ContDiffAt ℝ ∞ G w)
    (hZero : ∀ᶠ y in 𝓝 x, (G (y, 0)).2 = 0) :
    ∀ᶠ p in 𝓝 ((0, x, z) : Blow),
      ContDiffAt ℝ ∞ (realNormalBlowupDividedNormal G i) p ∧
      (G (realNormalBlowupAmbientPoint i p)).2 = p.1 • realNormalBlowupDividedNormal G i p := by
  let f (p : Blow) := (G (realNormalBlowupAmbientPoint i p)).2
  have hAt : realNormalBlowupAmbientPoint i ((0, x, z) : Blow) = (x, 0) := by
    simp [realNormalBlowupAmbientPoint]
  have hNear : ∀ᶠ p in 𝓝 ((0, x, z) : Blow), ContDiffAt ℝ ∞ f p := by
    have hT : Tendsto (realNormalBlowupAmbientPoint i) (𝓝 ((0, x, z) : Blow)) (𝓝 ((x, 0) : Ambient)) := by
      rw [← hAt]
      exact (realNormalBlowupAmbientPoint_contDiff i).continuous.continuousAt
    filter_upwards [hT.eventually hG] with p hp
    exact contDiff_snd.contDiffAt.comp p (hp.comp p (realNormalBlowupAmbientPoint_contDiff i).contDiffAt)
  have hZero' : ∀ᶠ q in 𝓝 (x, z), f (0, q) = 0 := by
    filter_upwards [continuous_fst.continuousAt.eventually hZero] with q hq
    change (G (q.1, (0 : ℝ) • realProjectiveThreeLift i q.2)).2 = 0
    rw [zero_smul]
    exact hq
  exact radialDivision_eventually_smooth_pi f (x, z) hNear hZero'

/-- Its value at radius zero is precisely the actual derivative in the
homogeneous normal direction. -/
theorem realNormalBlowupDividedNormal_zero (G : Ambient → Ambient) (i : Fin 4) (x z : U)
    (hG : DifferentiableAt ℝ G ((x, 0) : Ambient)) :
    realNormalBlowupDividedNormal G i (0, x, z) =
      (fderiv ℝ G (x, 0) (0, realProjectiveThreeLift i z)).2 := by
  let p : Blow := (0, x, z)
  let a (q : Blow) := realNormalBlowupAmbientPoint i q
  have ha : a p = (x, 0) := by simp [a, realNormalBlowupAmbientPoint, p]
  have haD : DifferentiableAt ℝ a p := (realNormalBlowupAmbientPoint_contDiff i).differentiable (by simp) p
  have hDer := ((ContinuousLinearMap.snd ℝ U V).hasFDerivAt.comp p
    ((show HasFDerivAt G (fderiv ℝ G (a p)) (a p) from by rw [ha]; exact hG.hasFDerivAt).comp p
      haD.hasFDerivAt)).fderiv
  have hRay : HasFDerivAt (fun t : ℝ => a (t, x, z))
      ((0 : ℝ →L[ℝ] U).prod ((ContinuousLinearMap.id ℝ ℝ).smulRight (realProjectiveThreeLift i z))) 0 := by
    have h : HasFDerivAt (fun t : ℝ => t • realProjectiveThreeLift i z)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (realProjectiveThreeLift i z)) 0 :=
      (hasFDerivAt_id 0).smul_const _
    exact (hasFDerivAt_const (c := x) (0 : ℝ)).prodMk h
  have hIncl : HasFDerivAt (fun t : ℝ => (t, x, z)) (ContinuousLinearMap.inl ℝ ℝ (U × U)) 0 :=
    (hasFDerivAt_id 0).prodMk (hasFDerivAt_const (c := (x, z)) 0)
  have haD' : HasFDerivAt a (fderiv ℝ a p) p := haD.hasFDerivAt
  have hD' := haD'.comp (0 : ℝ) hIncl
  change HasFDerivAt (fun t : ℝ => a (t, x, z)) _ 0 at hD'
  have hD := hD'.unique hRay
  have hD1 : fderiv ℝ a p (1, 0) = (0, realProjectiveThreeLift i z) := by
    have h := DFunLike.congr_fun hD (1 : ℝ)
    simpa using h
  change radialDivision (fun w : Blow => (G (a w)).2) (0, x, z) = _
  rw [radialDivision_zero]
  change fderiv ℝ (fun w : Blow => (G (a w)).2) p (1, 0) = _
  change fderiv ℝ (fun w : Blow => (G (a w)).2) p = _ at hDer
  rw [hDer]
  change (fderiv ℝ G (a p) (fderiv ℝ a p (1, 0))).2 = _
  rw [ha, hD1]

/-- The regular blow-up transition keeps the original sign orbit and
uses absolute pivot value as the new nonnegative radius. -/
def realNormalBlowupTransition (G : Ambient → Ambient) (i j : Fin 4) (p : Blow) : Blow :=
  let v := realNormalBlowupDividedNormal G i p
  (p.1 * |v j|, (G (realNormalBlowupAmbientPoint i p)).1,
    realProjectivePivotCoordinates j (fun k => v k.val / v j))

set_option maxHeartbeats 10000000 in
private theorem realNormalBlowupTransition_contDiffAt_of_divided (G : Ambient → Ambient)
    (i j : Fin 4) (p : Blow)
    (hG : ContDiffAt ℝ ∞ G (realNormalBlowupAmbientPoint i p))
    (hv : ContDiffAt ℝ ∞ (realNormalBlowupDividedNormal G i) p)
    (hj : realNormalBlowupDividedNormal G i p j ≠ 0) :
    ContDiffAt ℝ ∞ (realNormalBlowupTransition G i j) p := by
  let v := realNormalBlowupDividedNormal G i
  have hCoord (k : Fin 4) : ContDiffAt ℝ ∞ (fun w : Blow => v w k) p :=
    ((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).contDiff.contDiffAt).comp p hv
  have hAbs : ContDiffAt ℝ ∞ (fun w : Blow => |v w j|) p := by
    rcases lt_or_gt_of_ne hj with hNeg | hPos
    · have hNear : ∀ᶠ w in 𝓝 p, v w j < 0 :=
        (hCoord j).continuousAt.eventually (isOpen_Iio.eventually_mem hNeg)
      exact ((hCoord j).neg).congr_of_eventuallyEq (hNear.mono (fun w hw => abs_of_neg hw))
    · have hMem : v p j ∈ Ioi (0 : ℝ) := hPos
      have hNear : ∀ᶠ w in 𝓝 p, 0 < v w j :=
        (hCoord j).continuousAt.eventually (isOpen_Ioi.eventually_mem hMem)
      exact (hCoord j).congr_of_eventuallyEq (hNear.mono (fun w hw => abs_of_pos hw))
  have hRad : ContDiffAt ℝ ∞ (fun w : Blow => w.1 * |v w j|) p :=
    contDiff_fst.contDiffAt.mul hAbs
  have hBase : ContDiffAt ℝ ∞ (fun w : Blow => (G (realNormalBlowupAmbientPoint i w)).1) p :=
    contDiff_fst.contDiffAt.comp p (hG.comp p (realNormalBlowupAmbientPoint_contDiff i).contDiffAt)
  have hRatios : ContDiffAt ℝ ∞ (fun w : Blow => (fun k : {k : Fin 4 // k ≠ j} => v w k.val / v w j)) p :=
    contDiffAt_pi.mpr (fun k => (hCoord k.val).div (hCoord j) hj)
  exact hRad.prodMk (hBase.prodMk ((realProjectivePivotCoordinates j).contDiff.comp_contDiffAt p hRatios))

/-- Smoothness at the exceptional divisor follows from smooth radial division. -/
theorem realNormalBlowupTransition_contDiffAt_zero (G : Ambient → Ambient) (i j : Fin 4)
    (x z : U)
    (hG : ∀ᶠ w in 𝓝 ((x, 0) : Ambient), ContDiffAt ℝ ∞ G w)
    (hZero : ∀ᶠ y in 𝓝 x, (G (y, 0)).2 = 0)
    (hj : realNormalBlowupDividedNormal G i (0, x, z) j ≠ 0) :
    ContDiffAt ℝ ∞ (realNormalBlowupTransition G i j) (0, x, z) := by
  apply realNormalBlowupTransition_contDiffAt_of_divided G i j (0, x, z) _ _ hj
  · change ContDiffAt ℝ ∞ G (x, (0 : ℝ) • realProjectiveThreeLift i z)
    rw [zero_smul]
    exact hG.self_of_nhds
  · exact (realNormalBlowupDividedNormal_eventually_smooth_zero G i x z hG hZero).self_of_nhds.1

/-- Away from the exceptional divisor the divided coordinate is ordinary
division by a nonzero radius, hence smooth. -/
theorem realNormalBlowupDividedNormal_contDiffAt_nonzero (G : Ambient → Ambient)
    (i : Fin 4) (p : Blow) (hp : p.1 ≠ 0)
    (hG : ContDiffAt ℝ ∞ G (realNormalBlowupAmbientPoint i p)) :
    ContDiffAt ℝ ∞ (realNormalBlowupDividedNormal G i) p := by
  have hNear : ∀ᶠ w in 𝓝 p, w.1 ≠ 0 :=
    continuous_fst.continuousAt.eventually (isOpen_ne.eventually_mem hp)
  have hF : ContDiffAt ℝ ∞ (fun w : Blow =>
      w.1⁻¹ • (G (realNormalBlowupAmbientPoint i w)).2) p :=
    (contDiff_fst.contDiffAt.inv hp).smul
      (contDiff_snd.contDiffAt.comp p (hG.comp p (realNormalBlowupAmbientPoint_contDiff i).contDiffAt))
  apply hF.congr_of_eventuallyEq
  filter_upwards [hNear] with w hw
  simp only [realNormalBlowupDividedNormal, radialDivision, if_neg hw]

theorem realNormalBlowupTransition_contDiffAt_nonzero (G : Ambient → Ambient)
    (i j : Fin 4) (p : Blow) (hp : p.1 ≠ 0)
    (hG : ContDiffAt ℝ ∞ G (realNormalBlowupAmbientPoint i p))
    (hj : realNormalBlowupDividedNormal G i p j ≠ 0) :
    ContDiffAt ℝ ∞ (realNormalBlowupTransition G i j) p :=
  realNormalBlowupTransition_contDiffAt_of_divided G i j p hG
    (realNormalBlowupDividedNormal_contDiffAt_nonzero G i p hp hG) hj

@[simp] theorem realProjectiveThreeLift_pivot (i : Fin 4) (z : U) :
    realProjectiveThreeLift i z i = 1 :=
  realProjectiveChartVector_pivot i _

/-- Normalizing the target pivot divides the original homogeneous vector
by its pivot coordinate. -/
theorem realProjectiveThreeLift_normalize (i : Fin 4) (v : V) (hv : v i ≠ 0) :
    realProjectiveThreeLift i (realProjectivePivotCoordinates i (fun j => v j.val / v i)) =
      (v i)⁻¹ • v := by
  unfold realProjectiveThreeLift
  rw [(realProjectivePivotCoordinates i).symm_apply_apply]
  funext j
  by_cases hj : j = i
  · subst j
    simp [realProjectiveChartVector, hv]
  · simp [realProjectiveChartVector, hj, div_eq_mul_inv, mul_comm]

/-- With positive radius the blow-down of a transitioned point is the
original ambient transition, choosing the representative with positive
target pivot. -/
theorem realNormalBlowupTransition_reconstruct (G : Ambient → Ambient)
    (i j : Fin 4) (p : Blow) (hp : 0 < p.1)
    (hj : realNormalBlowupDividedNormal G i p j ≠ 0) :
    let v := realNormalBlowupDividedNormal G i p
    realNormalBlowupAmbientPoint j (realNormalBlowupTransition G i j p) =
      ((G (realNormalBlowupAmbientPoint i p)).1,
        (|v j| / v j) • (G (realNormalBlowupAmbientPoint i p)).2) := by
  let v := realNormalBlowupDividedNormal G i p
  change (_, (p.1 * |v j|) • realProjectiveThreeLift j
    (realProjectivePivotCoordinates j (fun k => v k.val / v j))) = _
  rw [realProjectiveThreeLift_normalize j v hj, smul_smul,
    ← realNormalBlowupDividedNormal_nonzero_radius G i p hp.ne', smul_smul]
  congr 1
  congr 1
  ring

theorem realNormalBlowupTransition_radius_pos (G : Ambient → Ambient)
    (i j : Fin 4) (p : Blow) (hp : 0 < p.1)
    (hj : realNormalBlowupDividedNormal G i p j ≠ 0) :
    0 < (realNormalBlowupTransition G i j p).1 :=
  mul_pos hp (abs_pos.mpr hj)

end

end Uniruledness.AbelianCover
