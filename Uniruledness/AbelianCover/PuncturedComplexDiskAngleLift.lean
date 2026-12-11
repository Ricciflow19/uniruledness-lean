import Uniruledness.AbelianCover.PuncturedComplexDiskFundamentalGroup

/-!
# Winding via a continuous real argument along a loop
-/

namespace Uniruledness.AbelianCover

open Set unitInterval

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- A continuous real argument lift computes the winding coordinate
by its increment divided by `2π`. -/
theorem puncturedComplexDisk_winding_eq_of_angle_lift {r : ℝ} {z : puncturedComplexDisk r}
    (p : Path z z) (F : C(I, ℝ))
    (hF : ∀ t, Complex.exp ((F t : ℂ) * Complex.I) = (p t).val / (‖(p t).val‖ : ℂ)) :
    (((puncturedComplexDiskFundamentalGroupEquiv z)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))).toAdd : ℝ) =
      (F 1 - F 0) / (2 * Real.pi) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let e := puncturedComplexDiskPolar r
  let ψ := AddCircle.homeomorphCircle'
  let q := (((p.map e.continuous).map continuous_snd).map ψ.symm.continuous)
  have hLift : (fun t : ℝ => (t : AddCircle (2 * Real.pi))) ∘ F = q := by
    funext t
    apply ψ.injective
    change ψ ((F t : ℝ) : AddCircle (2 * Real.pi)) = ψ (ψ.symm ((e (p t)).2))
    rw [ψ.apply_symm_apply, AddCircle.homeomorphCircle'_apply_mk]
    apply Subtype.ext
    change (Circle.exp (F t) : ℂ) = (p t).val / (‖(p t).val‖ : ℂ)
    rw [Circle.coe_exp]
    exact hF t
  change (AddCircle.windingNumber (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) : ℝ) = _
  exact AddCircle.windingNumber_eq_div q F hLift

private theorem puncturedDisk_arg_value {r : ℝ} (z : puncturedComplexDisk r) :
    Complex.exp ((z.val.arg : ℂ) * Complex.I) = z.val / (‖z.val‖ : ℂ) := by
  have hz : z.val ≠ 0 := fun h => z.property.2 (mem_singleton_iff.mpr h)
  have hN : (‖z.val‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
  apply (eq_div_iff hN).mpr
  rw [mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I _

private theorem puncturedDisk_arg_neg_value {r : ℝ} (z : puncturedComplexDisk r) :
    Complex.exp ((((-z.val).arg + Real.pi : ℝ) : ℂ) * Complex.I) =
      z.val / (‖z.val‖ : ℂ) := by
  let w : puncturedComplexDisk r := ⟨-z.val,
    ⟨by simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using z.property.1,
      fun h => z.property.2 (mem_singleton_iff.mpr (neg_eq_zero.mp (mem_singleton_iff.mp h)))⟩⟩
  have hW := puncturedDisk_arg_value w
  change Complex.exp (((-z.val).arg : ℂ) * Complex.I) = -z.val / (‖-z.val‖ : ℂ) at hW
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, hW, norm_neg, Complex.exp_pi_mul_I]
  ring

private def argOfSlitPath {r : ℝ} {a b : puncturedComplexDisk r} (p : Path a b)
    (hp : ∀ s, (p s).val ∈ Complex.slitPlane) : Path a.val.arg b.val.arg where
  toFun t := (p t).val.arg
  source' := by rw [p.source]
  target' := by rw [p.target]
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let f : I → ℂ := fun s => (p s).val
    change ContinuousAt (Complex.arg ∘ f) t
    have h : ContinuousAt f t := (continuous_subtype_val.comp p.continuous).continuousAt
    exact (Complex.continuousAt_arg (hp t)).comp h

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem argLift_trans {r : ℝ} {a b c : puncturedComplexDisk r} {d e g : ℝ}
    (p : Path a b) (q : Path b c) (P : Path d e) (Q : Path e g)
    (hP : ∀ t, Complex.exp ((P t : ℂ) * Complex.I) = (p t).val / (‖(p t).val‖ : ℂ))
    (hQ : ∀ t, Complex.exp ((Q t : ℂ) * Complex.I) = (q t).val / (‖(q t).val‖ : ℂ)) (t : I) :
    Complex.exp (((P.trans Q) t : ℂ) * Complex.I) =
      ((p.trans q) t).val / (‖((p.trans q) t).val‖ : ℂ) := by
  simp only [Path.trans_apply]
  split_ifs <;> first | exact hP _ | exact hQ _

set_option maxRecDepth 3072 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A loop running along the lower, right, upper, and left half-planes
has positive winding one about the origin. -/
theorem puncturedComplexDisk_winding_of_four_halfPlane_paths {r : ℝ}
    {a b c d : puncturedComplexDisk r} (bottom : Path a b) (right : Path b c)
    (top : Path c d) (left : Path d a)
    (hBottom : ∀ t, (bottom t).val.im < 0) (hRight : ∀ t, 0 < (right t).val.re)
    (hTop : ∀ t, 0 < (top t).val.im) (hLeft : ∀ t, (left t).val.re < 0) :
    ((puncturedComplexDiskFundamentalGroupEquiv a) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (((bottom.trans right).trans top).trans left)))).toAdd = 1 := by
  let P := argOfSlitPath bottom (fun t => Or.inr (hBottom t).ne)
  let Q := argOfSlitPath right (fun t => Or.inl (hRight t))
  let S := argOfSlitPath top (fun t => Or.inr (hTop t).ne')
  let L : Path d.val.arg (a.val.arg + 2 * Real.pi) :=
    { toFun := fun t => (-(left t).val).arg + Real.pi
      source' := by
        rw [left.source, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (show 0 < d.val.im by simpa only [top.target] using hTop 1)]
        ring
      target' := by
        rw [left.target, Complex.arg_neg_eq_arg_add_pi_of_im_neg (show a.val.im < 0 by simpa only [bottom.source] using hBottom 0)]
        ring
      continuous_toFun := by
        let f : I → ℂ := fun t => -(left t).val
        have hArg : Continuous (Complex.arg ∘ f) := by
          apply continuous_iff_continuousAt.mpr
          intro t
          have hSlit : f t ∈ Complex.slitPlane := Or.inl (by
            simpa only [f, Complex.neg_re] using neg_pos.mpr (hLeft t))
          have h : ContinuousAt f t := (continuous_subtype_val.comp left.continuous).neg.continuousAt
          exact (Complex.continuousAt_arg hSlit).comp h
        exact hArg.add continuous_const }
  let F := ((P.trans Q).trans S).trans L
  have hBR := argLift_trans bottom right P Q (fun t => puncturedDisk_arg_value (bottom t))
    (fun t => puncturedDisk_arg_value (right t))
  have hBRT := argLift_trans (bottom.trans right) top (P.trans Q) S hBR
    (fun t => puncturedDisk_arg_value (top t))
  have hF := argLift_trans ((bottom.trans right).trans top) left ((P.trans Q).trans S) L hBRT
    (fun t => puncturedDisk_arg_neg_value (left t))
  have h := puncturedComplexDisk_winding_eq_of_angle_lift (((bottom.trans right).trans top).trans left) F.toContinuousMap hF
  have hΔ : (F 1 - F 0) / (2 * Real.pi) = 1 := by
    rw [F.target, F.source]
    apply (div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mpr
    ring
  exact_mod_cast h.trans hΔ

end

end Uniruledness.AbelianCover
