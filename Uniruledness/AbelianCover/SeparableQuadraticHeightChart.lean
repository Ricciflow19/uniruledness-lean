import Uniruledness.AbelianCover.QuadraticMorseAxisSplitting
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! On either regular end of a quadratic Morse chart one can
use height and the transverse vector as coordinates. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Replace the positive longitudinal coordinate by the
height of a separable quadratic model. The sign of the
quadratic coefficient determines which side of the critical
value is reached along the axis. -/
def separableQuadraticHeightChart
    (Q : V → ℝ) (hQ : Continuous Q) (a k : ℝ) (hk : k ≠ 0) :
    OpenPartialHomeomorph (ℝ × V) (ℝ × V) where
  toFun z := (a + k * z.1 ^ 2 + Q z.2, z.2)
  invFun w := (Real.sqrt ((w.1 - a - Q w.2) / k), w.2)
  source := Ioi 0 ×ˢ univ
  target := {w | 0 < (w.1 - a - Q w.2) / k}
  map_source' z hz := by
    have h : 0 < z.1 := hz.1
    change 0 < (a + k * z.1 ^ 2 + Q z.2 - a - Q z.2) / k
    rw [show a + k * z.1 ^ 2 + Q z.2 - a - Q z.2 = k * z.1 ^ 2 by ring,
      mul_div_cancel_left₀ _ hk]
    positivity
  map_target' w hw := ⟨Real.sqrt_pos.2 hw, mem_univ _⟩
  left_inv' z hz := by
    have h : 0 < z.1 := hz.1
    apply Prod.ext
    · change Real.sqrt ((a + k * z.1 ^ 2 + Q z.2 - a - Q z.2) / k) = z.1
      rw [show a + k * z.1 ^ 2 + Q z.2 - a - Q z.2 = k * z.1 ^ 2 by ring,
        mul_div_cancel_left₀ _ hk, Real.sqrt_sq h.le]
    · rfl
  right_inv' w hw := by
    apply Prod.ext
    · change a + k * (Real.sqrt ((w.1 - a - Q w.2) / k)) ^ 2 + Q w.2 = w.1
      have hp : 0 < (w.1 - a - Q w.2) / k := hw
      rw [Real.sq_sqrt hp.le]
      field_simp
      ring
    · rfl
  open_source := isOpen_Ioi.prod isOpen_univ
  open_target :=
    isOpen_lt continuous_const (((continuous_fst.sub continuous_const).sub
      (hQ.comp continuous_snd)).div_const k)
  continuousOn_toFun :=
    (((continuous_const.add ((continuous_fst.pow 2).const_mul k)).add
      (hQ.comp continuous_snd)).prodMk continuous_snd).continuousOn
  continuousOn_invFun :=
    ((Real.continuous_sqrt.comp (((continuous_fst.sub continuous_const).sub
      (hQ.comp continuous_snd)).div_const k)).prodMk continuous_snd).continuousOn

/-- Both directions of the quadratic height chart are smooth
on their open domains. -/
theorem separableQuadraticHeightChart_smooth
    (Q : V → ℝ) (hQ : ContDiff ℝ ∞ Q) (a k : ℝ) (hk : k ≠ 0) :
    ContDiffOn ℝ ∞ (separableQuadraticHeightChart Q hQ.continuous a k hk)
      (separableQuadraticHeightChart Q hQ.continuous a k hk).source ∧
    ContDiffOn ℝ ∞ (separableQuadraticHeightChart Q hQ.continuous a k hk).symm
      (separableQuadraticHeightChart Q hQ.continuous a k hk).target := by
  let T := separableQuadraticHeightChart Q hQ.continuous a k hk
  constructor
  · have hSm : ContDiff ℝ ∞ (fun z : ℝ × V => a + k * z.1 ^ 2 + Q z.2) :=
      (contDiff_const.add (contDiff_const.mul (contDiff_fst.pow 2))).add (hQ.comp contDiff_snd)
    exact (hSm.prodMk contDiff_snd).contDiffOn
  · let r (w : ℝ × V) := (w.1 - a - Q w.2) / k
    have hR : ContDiff ℝ ∞ r :=
      ((contDiff_fst.sub contDiff_const).sub (hQ.comp contDiff_snd)).div_const k
    change ContDiffOn ℝ ∞ (fun w : ℝ × V => (Real.sqrt (r w), w.2)) T.target
    intro w hw
    have hr : 0 < r w := hw
    exact ((hR.contDiffAt.sqrt hr.ne').prodMk contDiff_snd.contDiffAt).contDiffWithinAt

end

end Uniruledness.AbelianCover
