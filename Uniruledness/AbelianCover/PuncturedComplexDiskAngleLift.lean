import Uniruledness.AbelianCover.PuncturedComplexDiskFundamentalGroup

/-!
# Winding via a continuous real argument along a loop
-/

namespace Uniruledness.AbelianCover

open Set unitInterval

noncomputable section

/-- The integer winding coordinate at an arbitrary point on the unit circle. -/
def unitCircleWinding (z : Circle) : FundamentalGroup Circle z ≃* Multiplicative ℤ := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let e := AddCircle.homeomorphCircle'.symm
  exact (fundamentalGroupHomeomorphEquiv e z).trans (AddCircle.windingNumberIso (e z))

set_option backward.isDefEq.respectTransparency false in
theorem unitCircleWinding_eq_of_angle_lift {z : Circle} (p : Path z z) (F : C(I, ℝ))
    (hF : ∀ t, Complex.exp ((F t : ℂ) * Complex.I) = (p t).val) :
    ((unitCircleWinding z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))).toAdd : ℝ) =
      (F 1 - F 0) / (2 * Real.pi) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let ψ := AddCircle.homeomorphCircle'
  let q := p.map ψ.symm.continuous
  have hLift : (fun t : ℝ => (t : AddCircle (2 * Real.pi))) ∘ F = q := by
    funext t
    apply ψ.injective
    change ψ ((F t : ℝ) : AddCircle (2 * Real.pi)) = ψ (ψ.symm (p t))
    rw [ψ.apply_symm_apply, AddCircle.homeomorphCircle'_apply_mk]
    apply Subtype.ext
    change (Circle.exp (F t) : ℂ) = (p t).val
    rw [Circle.coe_exp]
    exact hF t
  change (AddCircle.windingNumber (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) : ℝ) = _
  exact AddCircle.windingNumber_eq_div q F hLift

set_option backward.isDefEq.respectTransparency false in
/-- A continuous real argument lift computes the winding coordinate
by its increment divided by `2π`. -/
theorem puncturedComplexDisk_winding_eq_of_angle_lift {r : ℝ} {z : puncturedComplexDisk r}
    (p : Path z z) (F : C(I, ℝ))
    (hF : ∀ t, Complex.exp ((F t : ℂ) * Complex.I) = (p t).val / (‖(p t).val‖ : ℂ)) :
    (((puncturedComplexDiskFundamentalGroupEquiv z)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))).toAdd : ℝ) =
      (F 1 - F 0) / (2 * Real.pi) := by
  let e := puncturedComplexDiskPolar r
  exact unitCircleWinding_eq_of_angle_lift ((p.map e.continuous).map continuous_snd) F hF

private theorem complex_arg_value (z : ℂ) (hz : z ≠ 0) :
    Complex.exp ((z.arg : ℂ) * Complex.I) = z / (‖z‖ : ℂ) := by
  have hN : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
  apply (eq_div_iff hN).mpr
  rw [mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I _

private theorem complex_arg_neg_value (z : ℂ) (hz : z ≠ 0) :
    Complex.exp ((((-z).arg + Real.pi : ℝ) : ℂ) * Complex.I) = z / (‖z‖ : ℂ) := by
  have hW := complex_arg_value (-z) (neg_ne_zero.mpr hz)
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, hW, norm_neg, Complex.exp_pi_mul_I]
  ring

private def argOfSlitPath {X : Type*} [TopologicalSpace X] {a b : X} (f : C(X, ℂ)) (p : Path a b)
    (hp : ∀ s, f (p s) ∈ Complex.slitPlane) : Path (f a).arg (f b).arg where
  toFun t := (f (p t)).arg
  source' := by rw [p.source]
  target' := by rw [p.target]
  continuous_toFun := by
    exact Complex.continuousOn_arg.comp_continuous (f.continuous.comp p.continuous) hp

private theorem path_relation_trans {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {a b c : A} {d e g : B} (R : A → B → Prop)
    (p : Path a b) (q : Path b c) (P : Path d e) (Q : Path e g)
    (hP : ∀ t, R (p t) (P t)) (hQ : ∀ t, R (q t) (Q t)) (t : I) :
    R ((p.trans q) t) ((P.trans Q) t) := by
  rw [Path.trans_apply p q, Path.trans_apply P Q]
  split_ifs <;> first | exact hP _ | exact hQ _

/-- In a vertical half-plane that misses zero, a loop has a continuous
argument with equal initial and final values. -/
theorem argument_lift_of_verticalHalfPlane_loop {X : Type*} [TopologicalSpace X]
    (f : C(X, ℂ)) {o : X} (p : Path o o)
    (h : (∀ t, 0 < (f (p t)).re) ∨ (∀ t, (f (p t)).re < 0)) :
    ∃ F : C(I, ℝ), (∀ t, Complex.exp ((F t : ℂ) * Complex.I) = f (p t) / (‖f (p t)‖ : ℂ)) ∧
      F 1 - F 0 = 0 := by
  rcases h with h | h
  · let F := argOfSlitPath f p (fun t => Or.inl (h t))
    refine ⟨F.toContinuousMap, fun t => complex_arg_value _ (fun hz => by simpa [hz] using h t), ?_⟩
    change F 1 - F 0 = 0
    rw [F.target, F.source, sub_self]
  · let g : C(X, ℂ) := ⟨fun z => -f z, f.continuous.neg⟩
    let F := argOfSlitPath g p (fun t => Or.inl (by
      change (-f (p t)).re > 0
      rw [Complex.neg_re]
      exact neg_pos.mpr (h t)))
    let A : C(I, ℝ) := ⟨fun t => F t + Real.pi, F.continuous.add continuous_const⟩
    refine ⟨A, fun t => complex_arg_neg_value _ (fun hz => by simpa [hz] using h t), ?_⟩
    change (F 1 + Real.pi) - (F 0 + Real.pi) = 0
    rw [F.target, F.source, sub_self]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A continuous map sending the four sides of a loop to the lower,
right, upper, and left half-planes has an argument lift with increment `2π`. -/
theorem argument_lift_of_four_halfPlane_paths {X : Type*} [TopologicalSpace X] (f : C(X, ℂ))
    {a b c d : X} (bottom : Path a b) (right : Path b c)
    (top : Path c d) (left : Path d a)
    (hBottom : ∀ t, (f (bottom t)).im < 0) (hRight : ∀ t, 0 < (f (right t)).re)
    (hTop : ∀ t, 0 < (f (top t)).im) (hLeft : ∀ t, (f (left t)).re < 0) :
    ∃ F : C(I, ℝ),
      (∀ t, Complex.exp ((F t : ℂ) * Complex.I) =
        f ((((bottom.trans right).trans top).trans left) t) /
          (‖f ((((bottom.trans right).trans top).trans left) t)‖ : ℂ)) ∧
      F 1 - F 0 = 2 * Real.pi := by
  let P := argOfSlitPath f bottom (fun t => Or.inr (hBottom t).ne)
  let Q := argOfSlitPath f right (fun t => Or.inl (hRight t))
  let S := argOfSlitPath f top (fun t => Or.inr (hTop t).ne')
  let L : Path (f d).arg ((f a).arg + 2 * Real.pi) :=
    { toFun := fun t => (-(f (left t))).arg + Real.pi
      source' := by
        rw [left.source, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (show 0 < (f d).im by simpa only [top.target] using hTop 1)]
        ring
      target' := by
        rw [left.target, Complex.arg_neg_eq_arg_add_pi_of_im_neg (show (f a).im < 0 by simpa only [bottom.source] using hBottom 0)]
        ring
      continuous_toFun := by
        let g : I → ℂ := fun t => -(f (left t))
        have hArg : Continuous (Complex.arg ∘ g) := Complex.continuousOn_arg.comp_continuous
          (f.continuous.comp left.continuous).neg (fun t => Or.inl (by
            simpa only [g, Complex.neg_re] using neg_pos.mpr (hLeft t)))
        exact hArg.add continuous_const }
  let F := ((P.trans Q).trans S).trans L
  let R (z : X) (θ : ℝ) := Complex.exp ((θ : ℂ) * Complex.I) = f z / (‖f z‖ : ℂ)
  have hBR := path_relation_trans R bottom right P Q
    (fun t => complex_arg_value (f (bottom t)) (fun h => by simpa [h] using hBottom t))
    (fun t => complex_arg_value (f (right t)) (fun h => by simpa [h] using hRight t))
  have hBRT := path_relation_trans R (bottom.trans right) top (P.trans Q) S hBR
    (fun t => complex_arg_value (f (top t)) (fun h => by simpa [h] using hTop t))
  have hF := path_relation_trans R ((bottom.trans right).trans top) left ((P.trans Q).trans S) L hBRT
    (fun t => complex_arg_neg_value (f (left t)) (fun h => by simpa [h] using hLeft t))
  refine ⟨F.toContinuousMap, hF, ?_⟩
  change F 1 - F 0 = 2 * Real.pi
  rw [F.target, F.source]
  ring

/-- A loop running along the lower, right, upper, and left half-planes
has positive winding one about the origin. -/
theorem puncturedComplexDisk_winding_of_four_halfPlane_paths {r : ℝ}
    {a b c d : puncturedComplexDisk r} (bottom : Path a b) (right : Path b c)
    (top : Path c d) (left : Path d a)
    (hBottom : ∀ t, (bottom t).val.im < 0) (hRight : ∀ t, 0 < (right t).val.re)
    (hTop : ∀ t, 0 < (top t).val.im) (hLeft : ∀ t, (left t).val.re < 0) :
    ((puncturedComplexDiskFundamentalGroupEquiv a) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (((bottom.trans right).trans top).trans left)))).toAdd = 1 := by
  obtain ⟨F, hF, hInc⟩ := argument_lift_of_four_halfPlane_paths
    (⟨Subtype.val, continuous_subtype_val⟩ : C(puncturedComplexDisk r, ℂ))
    bottom right top left hBottom hRight hTop hLeft
  have h := puncturedComplexDisk_winding_eq_of_angle_lift (((bottom.trans right).trans top).trans left) F hF
  have hΔ : (F 1 - F 0) / (2 * Real.pi) = 1 := by
    rw [hInc, div_self (by positivity)]
  exact_mod_cast h.trans hΔ

end

end Uniruledness.AbelianCover
