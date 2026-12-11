import Uniruledness.AbelianCover.ToricBranchAffineCrossingChart
import Uniruledness.AbelianCover.ToricBranchMovingMeridianTransport

/-!
# Modeling an isolated moving circle in crossing coordinates
-/

namespace Uniruledness.AbelianCover

open Set unitInterval

noncomputable section

private abbrev X := ToricBranchArrangementRealComplement

private def movingCircleBranchValue (i k : Fin 4) (p : ToricBranchMeridianParameters i) (t : I) : ℂ :=
  toricBranchMovingMeridianBranchValue k (toricBranchMovingMeridianCircle i (p, t))

private theorem movingCircleBranchValue_ne_zero (i k : Fin 4) (p : ToricBranchMeridianParameters i)
    (t : I) : movingCircleBranchValue i k p t ≠ 0 :=
  sub_ne_zero.mpr ((toricBranchMovingMeridianCircle i (p, t)).property k)

private theorem movingCircleBranchValue_continuous (i k : Fin 4) (p : ToricBranchMeridianParameters i) :
    Continuous (movingCircleBranchValue i k p) :=
  (toricBranchMovingMeridianBranchValue k).continuous.comp
    ((toricBranchMovingMeridianCircle i).continuous.comp (continuous_const.prodMk continuous_id))

private theorem movingCircleBranchValue_eq_active_plus_gap (i k : Fin 4)
    (p : ToricBranchMeridianParameters i) (t : I) :
    movingCircleBranchValue i k p t = movingCircleBranchValue i i p t +
      ((toricBranchArrangementRealPuncture i p.val.1 -
        toricBranchArrangementRealPuncture k p.val.1 : ℝ) : ℂ) := by
  unfold movingCircleBranchValue
  rw [toricBranchMovingMeridianCircle_branchValue_eq, toricBranchMovingMeridianCircle_branchValue_eq]
  simp only [sub_self, Complex.ofReal_zero, zero_sub]
  ring

private def movingCircleDiskPoint (i k : Fin 4) (p : ToricBranchMeridianParameters i)
    (ρ : ℝ) (t : I) (h : ‖movingCircleBranchValue i k p t‖ < ρ) : puncturedComplexDisk ρ :=
  ⟨movingCircleBranchValue i k p t,
    by simpa only [Metric.mem_ball, dist_zero_right] using h,
    fun hz => movingCircleBranchValue_ne_zero i k p t (mem_singleton_iff.mp hz)⟩

/-- A radius bound that keeps the isolated circle within a crossing bidisk. -/
def ToricMovingCircleInBidisk (i k : Fin 4) (p : ToricBranchMeridianParameters i) (ρ : ℝ) : Prop :=
  |toricBranchArrangementRealPuncture i p.val.1 - toricBranchArrangementRealPuncture k p.val.1| + p.val.2 < ρ

private theorem movingCircleBidisk_sizes (i k : Fin 4) (p : ToricBranchMeridianParameters i)
    {ρ : ℝ} (h : ToricMovingCircleInBidisk i k p ρ) (t : I) :
    ‖movingCircleBranchValue i i p t‖ < ρ ∧ ‖movingCircleBranchValue i k p t‖ < ρ := by
  let d := toricBranchArrangementRealPuncture i p.val.1 - toricBranchArrangementRealPuncture k p.val.1
  change |d| + p.val.2 < ρ at h
  have hNorm : ‖movingCircleBranchValue i i p t‖ = p.val.2 :=
    toricBranchMovingMeridianCircle_branchValue_radius i p t
  constructor
  · rw [hNorm]
    linarith [abs_nonneg d]
  · rw [movingCircleBranchValue_eq_active_plus_gap]
    exact (norm_add_le _ _).trans_lt (by
      rw [hNorm, Complex.norm_real, Real.norm_eq_abs]
      linarith)

def toricMovingCircleBidiskPoint (i k : Fin 4) (p : ToricBranchMeridianParameters i)
    {ρ : ℝ} (h : ToricMovingCircleInBidisk i k p ρ) (t : I) : puncturedComplexDisk ρ × puncturedComplexDisk ρ :=
  (movingCircleDiskPoint i i p ρ t (movingCircleBidisk_sizes i k p h t).1,
    movingCircleDiskPoint i k p ρ t (movingCircleBidisk_sizes i k p h t).2)

def toricMovingCircleBidiskPath (i k : Fin 4) (p : ToricBranchMeridianParameters i)
    {ρ : ℝ} (h : ToricMovingCircleInBidisk i k p ρ) :
    Path (toricMovingCircleBidiskPoint i k p h 0) (toricMovingCircleBidiskPoint i k p h 0) where
  toFun := toricMovingCircleBidiskPoint i k p h
  continuous_toFun := by
    apply Continuous.prodMk
    · exact (movingCircleBranchValue_continuous i i p).subtype_mk _
    · exact (movingCircleBranchValue_continuous i k p).subtype_mk _
  source' := rfl
  target' := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg (toricBranchMovingMeridianBranchValue i)
        (toricBranchMovingMeridianCircle_endpoints i p).symm
    · exact congrArg (toricBranchMovingMeridianBranchValue k)
        (toricBranchMovingMeridianCircle_endpoints i p).symm

private theorem movingCircleBranchValue_eq_lineValue (i k : Fin 4)
    (p : ToricBranchMeridianParameters i) (t : I) :
    movingCircleBranchValue i k p t =
      toricBranchArrangementLineValue k ((p.val.1 : ℂ), (toricBranchMovingMeridianCircle i (p, t)).val.2) := by
  let w := (toricBranchMovingMeridianCircle i (p, t)).val.2
  change w - (toricBranchArrangementRealPuncture k p.val.1 : ℂ) =
    w + (toricBranchArrangementSlope k : ℂ) * (p.val.1 : ℂ) + (toricBranchArrangementOffset k : ℂ)
  unfold toricBranchArrangementRealPuncture
  push_cast
  ring

theorem toricMovingCircleBidiskPoint_inverse_coordinates (i k : Fin 4) (hik : i ≠ k)
    (p : ToricBranchMeridianParameters i) {ρ : ℝ} (h : ToricMovingCircleInBidisk i k p ρ) (t : I) :
    (toricBranchAffineCrossingChart i k hik).symm
      ((toricMovingCircleBidiskPoint i k p h t).1.val, (toricMovingCircleBidiskPoint i k p h t).2.val) =
      ((p.val.1 : ℂ), (toricBranchMovingMeridianCircle i (p, t)).val.2) := by
  let e := toricBranchAffineCrossingChart i k hik
  let z : ℂ × ℂ := ((p.val.1 : ℂ), (toricBranchMovingMeridianCircle i (p, t)).val.2)
  have hE : (movingCircleBranchValue i i p t, movingCircleBranchValue i k p t) = e z :=
    Prod.ext (movingCircleBranchValue_eq_lineValue i i p t) (movingCircleBranchValue_eq_lineValue i k p t)
  change e.symm (movingCircleBranchValue i i p t, movingCircleBranchValue i k p t) = z
  rw [hE, e.symm_apply_apply]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The bidisk model and the moving circle represent the same actual
points under the respective maps into the toric complement. -/
theorem toricMovingCircleBidiskPoint_map (i k : Fin 4) (hik : i ≠ k)
    (p : ToricBranchMeridianParameters i) {ρ : ℝ} (h : ToricMovingCircleInBidisk i k p ρ)
    (f : C(puncturedComplexDisk ρ × puncturedComplexDisk ρ, toricComplexBranchComplement))
    (hf : ∀ v, (f v).val = toricComplexVertexMap 2
      ![((toricBranchAffineCrossingChart i k hik).symm (v.1.val, v.2.val)).1, 1,
        ((toricBranchAffineCrossingChart i k hik).symm (v.1.val, v.2.val)).2]) (t : I) :
    f (toricMovingCircleBidiskPoint i k p h t) =
      toricBranchArrangementRealComplementMap (toricBranchMovingMeridianCircle i (p, t)) := by
  apply Subtype.ext
  rw [hf]
  rw [toricMovingCircleBidiskPoint_inverse_coordinates i k hik p h t] <;> rfl

theorem toricMovingCircleBidiskPath_active_positive_smul (i k : Fin 4)
    (p q : ToricBranchMeridianParameters i) {ρ : ℝ}
    (hp : ToricMovingCircleInBidisk i k p ρ) (hq : ToricMovingCircleInBidisk i k q ρ) (t : I) :
    (toricMovingCircleBidiskPath i k p hp t).1.val =
      (p.val.2 / q.val.2) • (toricMovingCircleBidiskPath i k q hq t).1.val := by
  change toricBranchMovingMeridianBranchValue i (toricBranchMovingMeridianCircle i (p, t)) =
    (p.val.2 / q.val.2) • toricBranchMovingMeridianBranchValue i (toricBranchMovingMeridianCircle i (q, t))
  rw [toricBranchMovingMeridianCircle_branchValue_eq, toricBranchMovingMeridianCircle_branchValue_eq]
  simp only [sub_self, Complex.ofReal_zero, zero_sub, Complex.real_smul, Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr q.property.1.ne'] <;> ring

theorem toricMovingCircleBidiskPath_inactive_halfPlane (i k : Fin 4) (hik : i ≠ k)
    (p : ToricBranchMeridianParameters i) {ρ : ℝ} (hp : ToricMovingCircleInBidisk i k p ρ) :
    ∃ s : ℝ, ∀ t, 0 < s * (toricMovingCircleBidiskPath i k p hp t).2.val.re := by
  let d := toricBranchArrangementRealPuncture i p.val.1 - toricBranchArrangementRealPuncture k p.val.1
  have hGap : p.val.2 < |d| := p.property.2 k hik.symm
  have hRe (t : I) : (movingCircleBranchValue i k p t).re = (movingCircleBranchValue i i p t).re + d := by
    rw [movingCircleBranchValue_eq_active_plus_gap, Complex.add_re, Complex.ofReal_re]
  have hRadius (t : I) : |(movingCircleBranchValue i i p t).re| ≤ p.val.2 := by
    rw [← toricBranchMovingMeridianCircle_branchValue_radius i p t]
    exact Complex.abs_re_le_norm _
  by_cases hd : 0 ≤ d
  · refine ⟨1, fun t => ?_⟩
    change 0 < 1 * (movingCircleBranchValue i k p t).re
    rw [one_mul, hRe]
    rw [abs_of_nonneg hd] at hGap
    linarith [(abs_le.mp (hRadius t)).1]
  · refine ⟨-1, fun t => ?_⟩
    change 0 < (-1) * (movingCircleBranchValue i k p t).re
    rw [hRe]
    rw [abs_of_nonpos (le_of_not_ge hd)] at hGap
    linarith [(abs_le.mp (hRadius t)).2]

theorem toricMovingCircleBidiskPoint_base_im (i k : Fin 4)
    (p : ToricBranchMeridianParameters i) {ρ : ℝ} (hp : ToricMovingCircleInBidisk i k p ρ) :
    (toricMovingCircleBidiskPoint i k p hp 0).1.val.im = -p.val.2 ∧
      (toricMovingCircleBidiskPoint i k p hp 0).2.val.im = -p.val.2 := by
  have h (j : Fin 4) : (movingCircleBranchValue i j p 0).im = -p.val.2 := by
    unfold movingCircleBranchValue
    rw [toricBranchMovingMeridianCircle_branchValue_eq]
    simp [Complex.sub_im, Complex.mul_im]
  exact ⟨h i, h k⟩

end

end Uniruledness.AbelianCover
